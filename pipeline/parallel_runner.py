"""Parallel batch proving.

Splits the pending proof files into ``workers`` buckets and runs one fully
independent agent stack per bucket *in parallel*. Each worker is a separate
OS process with:

* its own ``rocq-mcp`` subprocess (the client always spawns one per
  ``prove_file``, so workers never share an interactive Coq session);
* its own *isolated* memory directory + Chroma persist dir (so concurrent
  processes never corrupt the shared, multi-process-unsafe memory store).

Why a separate, upfront, *serial* prebuild
------------------------------------------
``prebuild_dependencies`` compiles the shared ``*.vo`` dependencies into the
project tree. If several workers prebuilt overlapping dependencies at the same
time they would race on the same ``.vo`` outputs. So the runner prebuilds once
in the parent process and workers run with ``skip_prebuild=True``.

File partitioning is by *file*, and each worker patches only the files in its
own bucket and writes ideas under ``proof_ideas/<func>/`` keyed by file — so no
two workers ever write the same ``.v`` / idea file.
"""

from __future__ import annotations

import heapq
import logging
import re
import shutil
from concurrent.futures import ProcessPoolExecutor
from multiprocessing import get_context
from pathlib import Path
from typing import Callable, Sequence

log = logging.getLogger("adaship.parallel")

_ADMITTED_RE = re.compile(r"^[ \t]*Admitted\.", re.M)


# ---------------------------------------------------------------------------
# Helpers
# ---------------------------------------------------------------------------


def count_admitted_theorems(path: Path | str) -> int:
    """Count ``Admitted.`` lemmas in a file (= theorems still to prove).

    Used as the per-file *weight* for load-balanced partitioning. Missing or
    unreadable files weigh 0 so they never starve a heavier file of a worker.
    """
    try:
        text = Path(path).read_text(errors="replace")
    except OSError:
        return 0
    return len(_ADMITTED_RE.findall(text))


def partition_files(
    files: Sequence[Path],
    n: int,
    *,
    weights: Sequence[int] | None = None,
) -> list[list[str]]:
    """Split ``files`` into at most ``n`` buckets, one bucket per worker.

    Two modes (a file is *never* split across workers in either):

    * ``weights is None`` → **round-robin** by file count. Cheap, dependency
      free, and the historical default; kept for callers that don't have (or
      care about) per-file theorem counts.
    * ``weights`` given → **LPT (longest-processing-time-first) bin packing**:
      sort files by weight (descending) and greedily drop each onto the
      currently least-loaded bucket. When one file carries far more theorems
      than the others this minimises the makespan (the slowest worker finishes
      much earlier than round-robin would allow), while still keeping the
      "one file → one worker" invariant the interactive rocq-mcp session needs.
    """
    n = max(1, int(n))
    if weights is None:
        buckets: list[list[str]] = [[] for _ in range(n)]
        for i, f in enumerate(files):
            buckets[i % n].append(str(f))
        return [b for b in buckets if b]

    items = [
        (str(f), max(0, int(w)))
        for f, w in zip(list(files), list(weights))
    ]
    # Heaviest first; tie-break on path so partitioning is deterministic.
    items.sort(key=lambda it: (-it[1], it[0]))
    out: list[list[str]] = [[] for _ in range(n)]
    # Min-heap of (current_load, insertion_order, bucket_index). The middle
    # field keeps ties stable (lower bucket index wins) and avoids comparing
    # bucket lists.
    heap = [(0, i, i) for i in range(n)]
    heapq.heapify(heap)
    for path, w in items:
        load, _order, idx = heapq.heappop(heap)
        out[idx].append(path)
        heapq.heappush(heap, (load + w, idx, idx))
    return [b for b in out if b]


def partition_files_by_theorems(
    files: Sequence[Path], n: int
) -> tuple[list[list[str]], dict[str, int]]:
    """LPT-partition ``files`` weighted by their ``Admitted.`` count.

    Returns ``(buckets, weight_by_file)`` so callers can also report the
    per-worker theorem load.
    """
    file_list = [str(f) for f in files]
    weight_by_file = {f: count_admitted_theorems(f) for f in file_list}
    weights = [weight_by_file[f] for f in file_list]
    buckets = partition_files(file_list, n, weights=weights)
    return buckets, weight_by_file


def _worker_memory_dirs(
    base_memory_root: str,
    base_chroma_dir: str,
    worker_id: int,
) -> tuple[str, str]:
    """Compute isolated per-worker memory + chroma directories.

    The worker dirs are *siblings* of the base dirs (``<name>_parallel/
    worker_<k>``) so seeding never copies a directory into itself.
    """
    mem_base = Path(base_memory_root).expanduser().resolve()
    mem_dir = mem_base.parent / f"{mem_base.name}_parallel" / f"worker_{worker_id}"
    if base_chroma_dir:
        ch_base = Path(base_chroma_dir).expanduser().resolve()
        ch_dir = ch_base.parent / f"{ch_base.name}_parallel" / f"worker_{worker_id}"
    else:
        ch_dir = mem_dir / "chroma_db"
    return str(mem_dir), str(ch_dir)


def _seed_worker_memory(base_root: str, worker_root: str, *, seed: bool) -> None:
    """Create the worker memory dir, optionally seeding from the shared base.

    We copy the human-readable cards + the lemma SQLite DB so each worker
    starts with previously learned memory, but skip the Chroma vector DB
    (each worker rebuilds its own index from the cards at startup, avoiding a
    multi-process-unsafe copy of a live DB).
    """
    worker = Path(worker_root)
    if worker.exists():
        shutil.rmtree(worker, ignore_errors=True)
    worker.mkdir(parents=True, exist_ok=True)
    base = Path(base_root) if base_root else None
    if not (seed and base and base.exists()):
        return
    skip = {"chroma_db", "chroma"}
    for child in base.iterdir():
        if child.name in skip or child.name.endswith("_parallel"):
            continue
        dest = worker / child.name
        try:
            if child.is_dir():
                shutil.copytree(child, dest, dirs_exist_ok=True)
            else:
                shutil.copy2(child, dest)
        except OSError:
            log.debug("failed to seed %s -> %s", child, dest, exc_info=True)


# Markdown memory card directories that are safe to merge across workers.
# The lemma SQLite DB is merged separately (``_merge_worker_lemma_dbs``);
# only the Chroma index is never merged (each store rebuilds its own).
_MERGEABLE_CARD_DIRS = (
    "proof_patterns",
    "failure_patterns",
    "pending/proof_pattern_candidates",
    "pending/failure_pattern_candidates",
)


def _merge_worker_lemma_dbs(base_root: str, worker_roots: list[str]) -> int:
    """Copy each worker's *new* lemma knowledge back into the base SQLite DB.

    Lemma knowledge lives only in SQLite (there are no markdown cards to
    rebuild it from), so without this merge everything a worker learned would
    be destroyed by the next run's seeding (``rmtree`` + re-copy from base).

    Deduplication is by lemma *title* (the lemma name): auto-generated ids
    differ across workers even when two workers learned the same lemma, while
    seeded copies of base entries are caught by the id check.
    Returns the number of newly copied entries.
    """
    from memory.lemma_db import LemmaKnowledgeDB

    base = Path(base_root) if base_root else None
    if not base or not base.exists():
        return 0
    base_db = LemmaKnowledgeDB(base)
    base_items = base_db.list_items(include_pending=True)
    seen_ids = {it.id for it in base_items}
    seen_titles = {it.title for it in base_items if it.title}
    copied = 0
    for wr in worker_roots:
        wroot = Path(wr)
        if not (wroot / "lemma_knowledge.sqlite3").exists():
            continue
        for item in LemmaKnowledgeDB(wroot).list_items(include_pending=True):
            if item.status not in ("active", "dormant", "pending"):
                continue
            if item.id in seen_ids or (item.title and item.title in seen_titles):
                continue
            if item.status == "pending":
                # Normalize entries written by older code revisions.
                item.status = "active"
                item.review_status = "auto_approved"
            item.path = base_db.path
            base_db.save(item)
            seen_ids.add(item.id)
            if item.title:
                seen_titles.add(item.title)
            copied += 1
    if copied:
        log.info("merged %d new lemma entrie(s) back into %s", copied, base)
    return copied


def _merge_card_fields(existing, incoming) -> bool:
    """Field-level upsert of ``incoming`` into ``existing`` (same memory id).

    Counters take the max (worker counts already include the seeded base
    counts), list fields are unioned, and body/status follow whichever copy
    was updated more recently. Returns True when anything changed.
    """
    changed = False
    for attr in ("usage_count", "success_count", "failure_count"):
        merged = max(getattr(existing, attr), getattr(incoming, attr))
        if merged != getattr(existing, attr):
            setattr(existing, attr, merged)
            changed = True
    if incoming.confidence > existing.confidence:
        existing.confidence = incoming.confidence
        changed = True
    for attr in (
        "tags",
        "agents",
        "related_patterns",
        "related_failures",
        "related_lemmas",
        "source_vcs",
    ):
        merged_list = list(getattr(existing, attr))
        for value in getattr(incoming, attr):
            if value not in merged_list:
                merged_list.append(value)
        if merged_list != getattr(existing, attr):
            setattr(existing, attr, merged_list)
            changed = True
    if (incoming.updated_at or "") > (existing.updated_at or "") and (
        incoming.body != existing.body
        or incoming.description != existing.description
        or incoming.status != existing.status
    ):
        existing.body = incoming.body
        existing.description = incoming.description
        existing.title = incoming.title or existing.title
        existing.status = incoming.status
        existing.last_used_at = incoming.last_used_at or existing.last_used_at
        changed = True
    return changed


def merge_worker_memory_back(base_root: str, worker_roots: list[str]) -> int:
    """Merge each worker's *new or modified* memory back into the base store.

    Cross-worker / cross-run sharing: workers run with isolated memory to stay
    multi-process safe, so they don't see each other's writes *during* a run.
    This consolidates what they each learned back into the shared base, so the
    *next* run benefits.

    Deduplication is by memory *id* (frontmatter) and normalized body hash —
    never by filename-collision suffixes, so re-seeded copies of base cards can
    no longer multiply as ``<name>__wN.md`` duplicates run after run:

    * archived/merged worker cards are skipped;
    * same id as base → field-level upsert into the base card;
    * identical body already in base (under any id) → skipped;
    * genuinely new cards are copied verbatim.

    Merges Markdown cards plus the SQLite lemma DB; only the Chroma index is
    per-worker and rebuilt locally, so it is not merged here. The base
    manifest is rebuilt once at the end. Returns the number of newly copied
    or updated cards/entries.
    """
    from memory.maintenance import _body_hash
    from memory.store import MemoryStore

    base = Path(base_root) if base_root else None
    if not base or not base.exists():
        return 0
    store = MemoryStore(base)
    base_by_id = {}
    seen_bodies: set[tuple[str, str]] = set()
    for item in store.list_items(
        types=["proof_pattern", "failure_pattern"], include_pending=True
    ):
        base_by_id[item.id] = item
        seen_bodies.add((item.type, _body_hash(item.body)))

    copied = 0
    with store.batch():
        for wr in worker_roots:
            wroot = Path(wr)
            if not wroot.exists():
                continue
            for sub in _MERGEABLE_CARD_DIRS:
                src = wroot / sub
                if not src.exists():
                    continue
                dst = base / sub
                dst.mkdir(parents=True, exist_ok=True)
                for md in sorted(src.glob("*.md")):
                    try:
                        witem = store.load_path(md)
                        if witem is None:
                            continue
                        # Dead cards carry no reusable knowledge.
                        if witem.status in ("archived", "merged") or witem.merged_into:
                            continue
                        existing = base_by_id.get(witem.id)
                        if existing is not None:
                            if _merge_card_fields(existing, witem):
                                store.save(existing, rebuild_indexes=False)
                                seen_bodies.add(
                                    (existing.type, _body_hash(existing.body))
                                )
                                copied += 1
                            continue
                        body_key = (witem.type, _body_hash(witem.body))
                        if body_key in seen_bodies:
                            # Same knowledge already in base under another id
                            # (e.g. two workers auto-slugged the same card).
                            continue
                        target = dst / md.name
                        i = 2
                        while target.exists():
                            # Distinct id whose filename happens to collide.
                            target = dst / f"{md.stem}_{i}{md.suffix}"
                            i += 1
                        target.write_text(
                            md.read_text(encoding="utf-8"), encoding="utf-8"
                        )
                        witem.path = target
                        base_by_id[witem.id] = witem
                        seen_bodies.add(body_key)
                        copied += 1
                    except OSError:
                        log.debug("failed to merge %s", md, exc_info=True)
        if copied:
            store.write_manifest()  # deferred by batch(); runs once on exit
    if copied:
        log.info("merged %d new/updated memory card(s) back into %s", copied, base)
    copied += _merge_worker_lemma_dbs(base_root, worker_roots)
    return copied


# ---------------------------------------------------------------------------
# Worker entry point (must be module-level so it is picklable under "spawn")
# ---------------------------------------------------------------------------


def _worker_main(payload: dict) -> list:
    """Run one bucket of files inside an isolated process. Returns ProofResults."""
    worker_id = payload["worker_id"]
    files = [Path(f) for f in payload["files"]]
    log_level = payload["log_level"]
    progress_queue = payload.get("progress_queue")

    logging.basicConfig(
        level=log_level,
        format=f"[w{worker_id}] %(message)s",
    )
    for noisy in ("urllib3", "httpx", "httpcore", "openai", "requests"):
        logging.getLogger(noisy).setLevel(logging.WARNING)
    wlog = logging.getLogger(f"adaship.parallel.w{worker_id}")

    def _emit_progress(kind: str, **fields: object) -> None:
        if progress_queue is None:
            return
        try:
            progress_queue.put((kind, fields))
        except Exception:
            pass

    def on_event(name: str, p: dict) -> None:
        # CHiP hole sub-proofs are labelled "<theorem>::<hole>"; they are
        # logged but excluded from the progress bar so only top-level
        # theorems count (display-only filter, no behaviour change).
        is_hole = "::" in str(p.get("theorem") or "")
        if name == "theorem.start":
            wlog.info("theorem: %s (%s)", p.get("theorem"), p.get("func"))
        elif name == "theorem.done":
            wlog.info("  -> proved (%d tactic(s))", p.get("tactics", 0))
            if not is_hole:
                _emit_progress("theorem", status="completed")
        elif name == "theorem.timeout":
            wlog.info("  -> TIMEOUT after %.0fs", p.get("timeout", 0))
            if not is_hole:
                _emit_progress("theorem", status="timeout")
        elif name == "theorem.giveup":
            wlog.info("  -> gave up (%d iters)", p.get("iterations", 0))
            if not is_hole:
                _emit_progress("theorem", status="giveup")
        # CHiP-mode theorems finish via these terminal events instead of
        # theorem.done/giveup, so count the top-level theorem here (its hole
        # sub-proofs were filtered out above).
        elif name == "chip.done":
            wlog.info(
                "  -> proved via CHiP (%d hole(s))", p.get("holes", 0)
            )
            if not is_hole:
                _emit_progress("theorem", status="completed")
        elif name == "chip.salvage":
            wlog.info(
                "  -> CHiP incomplete (%s/%s holes)",
                p.get("holes_done", 0), p.get("holes_total", 0),
            )
            if not is_hole:
                _emit_progress("theorem", status="failed")
        elif name == "chip.assembly_failed":
            wlog.info("  -> CHiP assembly failed")
            if not is_hole:
                _emit_progress("theorem", status="failed")
        elif name == "file.compile_ok":
            wlog.info("compile ok: %s", Path(str(p.get("file", ""))).name)
        elif name == "file.compile_failed":
            wlog.warning("compile failed: %s", str(p.get("error", ""))[:200])

    # Import here so the heavy modules load *inside* the worker process.
    from agent import build_agent

    agent = build_agent(
        config_path=Path(payload["config_path"]) if payload["config_path"] else None,
        verify_root=payload["verify_root"],
        on_event=on_event,
        memory_root=payload["memory_root"],
        chroma_persist_dir=payload["chroma_dir"],
    )

    results = []
    for f in files:
        wlog.info("file: %s", f)
        try:
            r = agent.prove_file(f, skip_prebuild=True)
        except Exception as e:  # never let one file kill the whole worker
            wlog.error("file crashed: %s — %s", f, e, exc_info=True)
            from agents.orchestrator import ProofResult

            func = ""
            try:
                func = agent.project.func_name_of(f)
            except Exception:
                pass
            r = ProofResult(file=str(f), func=func, error=f"worker crashed: {e}")
        results.append(r)
        _emit_progress("file")

    try:
        if agent.orchestrator.memory is not None:
            agent.orchestrator.memory.shutdown()
    except Exception:
        pass
    return results


# ---------------------------------------------------------------------------
# Public API
# ---------------------------------------------------------------------------


def _run_one_phase(
    *,
    files: list[str],
    worker_dirs: list[tuple[str, str]],
    config_path: Path | None,
    verify_root: str | None,
    log_level: int,
    progress_queue=None,
) -> list:
    """Fan one phase's files out across prepared worker slots and collect results."""
    n_buckets = min(len(worker_dirs), len(files))
    # Balance by theorem count (LPT) so one theorem-heavy file doesn't leave a
    # single worker grinding while the others sit idle.
    buckets, weight_by_file = partition_files_by_theorems(files, n_buckets)
    payloads: list[dict] = []
    for bid, bucket in enumerate(buckets):
        mem_dir, ch_dir = worker_dirs[bid]
        payloads.append(
            {
                "worker_id": bid,
                "files": bucket,
                "config_path": str(config_path) if config_path else "",
                "verify_root": verify_root,
                "memory_root": mem_dir,
                "chroma_dir": ch_dir,
                "log_level": log_level,
                "progress_queue": progress_queue,
            }
        )
        thms = sum(weight_by_file.get(f, 0) for f in bucket)
        log.info("  worker %d: %d file(s), %d theorem(s)", bid, len(bucket), thms)

    # "spawn" avoids fork-related deadlocks with the worker threads / native
    # libs (Chroma, SQLite) used inside each agent.
    ctx = get_context("spawn")
    results: list = []
    with ProcessPoolExecutor(max_workers=len(buckets), mp_context=ctx) as pool:
        futures = [pool.submit(_worker_main, p) for p in payloads]
        for fut in futures:
            try:
                results.extend(fut.result())
            except Exception as e:  # surface worker-process crashes
                log.error("worker process failed: %s", e, exc_info=True)
    return results


def run_parallel(
    *,
    phases: Sequence[Sequence[Path]],
    workers: int,
    config_path: Path | None,
    verify_root: str | None,
    base_memory_root: str,
    base_chroma_dir: str,
    seed_memory: bool,
    prebuild: bool,
    prebuild_fn: Callable[[Path], bool] | None = None,
    merge_memory_back: bool = True,
    log_level: int = logging.INFO,
    progress_queue=None,
) -> list:
    """Prove ``phases`` (ordered groups of files) across ``workers`` processes.

    Each phase runs fully before the next begins. Before each phase, the parent
    process prebuilds that phase's dependencies *serially* (so workers can skip
    prebuild and never race on ``.vo`` writes). Running strategy proofs as an
    earlier phase therefore means their freshly-proven ``.vo`` are rebuilt by
    the next phase's prebuild, so code/manual proofs see proven (not Admitted)
    strategy lemmas.

    Per-worker memory dirs are seeded once and *reused* across phases (so a
    worker slot accumulates its learnings); after all phases they are
    optionally merged back into the shared base.

    Returns a flat ``list[ProofResult]``.
    """
    phase_list = [[str(f) for f in p] for p in phases if p]
    if not phase_list:
        return []
    max_phase = max(len(p) for p in phase_list)
    n = max(1, min(int(workers), max_phase))

    # Prepare + seed isolated per-worker memory dirs ONCE; reuse across phases.
    worker_dirs: list[tuple[str, str]] = []
    for wid in range(n):
        mem_dir, ch_dir = _worker_memory_dirs(base_memory_root, base_chroma_dir, wid)
        _seed_worker_memory(base_memory_root, mem_dir, seed=seed_memory)
        worker_dirs.append((mem_dir, ch_dir))

    results: list = []
    for phase_idx, files in enumerate(phase_list, start=1):
        label = "strategy" if len(phase_list) > 1 and phase_idx == 1 else (
            "manual" if len(phase_list) > 1 else "all"
        )
        log.info(
            "Phase %d/%d (%s): %d file(s) across up to %d worker(s)",
            phase_idx, len(phase_list), label, len(files), n,
        )
        # Serial, in-parent prebuild for this phase's files (avoids .vo races
        # and rebuilds prior phases' freshly-proven .vo for this phase).
        if prebuild and prebuild_fn is not None:
            log.info("  prebuilding %d file(s) (serial)...", len(files))
            for f in files:
                if not prebuild_fn(Path(f)):
                    log.warning("  prebuild reported failure for %s", f)
        results.extend(
            _run_one_phase(
                files=files,
                worker_dirs=worker_dirs,
                config_path=config_path,
                verify_root=verify_root,
                log_level=log_level,
                progress_queue=progress_queue,
            )
        )

    if merge_memory_back and seed_memory:
        merge_worker_memory_back(base_memory_root, [d[0] for d in worker_dirs])
    return results
