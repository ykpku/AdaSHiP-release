"""AdaSHiP batch entry-point: prove every pending ``*_proof_manual*.v`` /
``*_strategy_proof.v`` file of a verification project.

Usage::

    python run.py --config config.yaml  # prove everything pending
    python run.py --func strlen         # restrict to strlen_proof_manual.v
    python run.py --file <abs-path>     # single file
    python run.py --skip-prebuild       # reuse existing .vo files
    python run.py --dry-run             # enumerate only
    python run.py --report out.json     # dump JSON report of outcomes
"""

from __future__ import annotations

import argparse
import datetime as _dt
import json
import logging
import re as _re
import sys
import threading
import time
from pathlib import Path

from agent import build_agent, ProofResult
from config import settings
from pipeline.progress import ProgressTracker

log = logging.getLogger("adaship.run")

_ADMITTED_COUNT_RE = _re.compile(r"^[ \t]*Admitted\.", _re.M)


def _count_pending_theorems(files: list[Path]) -> int:
    """Count ``Admitted.`` occurrences across files (= theorems still to prove)."""
    total = 0
    for f in files:
        try:
            text = Path(f).read_text(errors="replace")
        except OSError:
            continue
        total += len(_ADMITTED_COUNT_RE.findall(text))
    return total


def _advance_progress(tracker: ProgressTracker, name: str, payload: dict) -> None:
    """Map orchestrator events onto the progress tracker (theorem-level).

    CHiP hole sub-proofs are labelled ``<theorem>::<hole>`` (top-level Coq
    lemma names can never contain ``::``), so they are skipped here: only
    top-level theorems count towards the displayed progress. Display-only —
    proving behaviour and result definitions are unchanged.
    """
    if "::" in str(payload.get("theorem") or ""):
        return
    if name == "theorem.done":
        tracker.theorem_result("completed")
    elif name == "theorem.timeout":
        tracker.theorem_result("timeout")
    elif name == "theorem.giveup":
        tracker.theorem_result("giveup")
    # A CHiP-mode theorem finishes via these terminal events instead of
    # theorem.done/giveup (its holes' theorem.done events carry "::" labels
    # and are filtered above), so count the top-level theorem exactly once.
    elif name == "chip.done":
        tracker.theorem_result("completed")
    elif name in ("chip.salvage", "chip.assembly_failed"):
        tracker.theorem_result("failed")


def _short(text: object, limit: int = 120) -> str:
    """Render a compact one-line snippet for console logs."""
    s = str(text or "").replace("\n", " ⏎ ").strip()
    if len(s) <= limit:
        return s
    return s[: max(0, limit - 1)].rstrip() + "…"


def _setup_logging(args: argparse.Namespace) -> Path | None:
    """Configure console + optional file logging.

    Console output is intentionally tidy even with ``--verbose``. Detailed
    timestamps and any debug messages go to the log file so long runs remain
    readable while still being auditable afterwards.
    """
    log_path: Path | None = None
    if args.log_file:
        log_path = Path(args.log_file)
    elif args.report:
        log_path = Path(args.report).with_suffix(".log")
        if log_path == Path(args.report):
            # The report itself ends in ".log": writing the final report JSON
            # would truncate the event log. Keep them in separate files.
            log_path = log_path.with_name(log_path.stem + ".events.log")

    root = logging.getLogger()
    root.handlers.clear()
    root.setLevel(logging.DEBUG if args.verbose or log_path else logging.INFO)

    console = logging.StreamHandler()
    console.setLevel(logging.INFO)
    console.setFormatter(logging.Formatter("%(message)s"))
    root.addHandler(console)

    if log_path:
        log_path.parent.mkdir(parents=True, exist_ok=True)
        file_handler = logging.FileHandler(log_path, encoding="utf-8")
        file_handler.setLevel(logging.DEBUG if args.verbose else logging.INFO)
        file_handler.setFormatter(
            logging.Formatter(
                "%(asctime)s %(levelname).1s %(name)s: %(message)s",
                datefmt="%Y-%m-%d %H:%M:%S",
            )
        )
        root.addHandler(file_handler)

    # Keep HTTP/client libraries from flooding verbose runs. Our own modules
    # still log at DEBUG into the file when requested.
    for noisy in ("urllib3", "httpx", "httpcore", "openai", "requests"):
        logging.getLogger(noisy).setLevel(logging.WARNING)

    return log_path


def _log_event(name: str, payload: dict) -> None:
    """Structured one-line renderer for orchestrator events."""
    if name == "prebuild.start":
        log.info("  prebuild: start (%s)", payload.get("func", ""))
    elif name == "prebuild.done":
        log.info("  prebuild: ok (%s)", payload.get("func", ""))
    elif name == "file.start":
        theorems = payload.get("theorems") or []
        log.info("  admitted theorem(s): %d", len(theorems))
        log.debug("  theorem list: %s", ", ".join(map(str, theorems)))
    elif name == "theorem.start":
        log.info("")
        log.info("  theorem: %s", payload.get("theorem"))
        log.info("  func:    %s", payload.get("func"))
    elif name == "theorem.plan":
        log.info(
            "    plan: %d step(s)  idea=%s",
            payload.get("steps", 0),
            payload.get("idea_path", ""),
        )
    elif name == "step.start":
        log.info(
            "    step %-3s %s",
            payload.get("step"),
            _short(payload.get("desc"), 96),
        )
    elif name == "step.tactic":
        log.info("      tactic: %s", _short(payload.get("tactic"), 140))
    elif name == "step.judgment":
        log.info(
            "      judge:  %-12s %s",
            payload.get("verdict"),
            _short(payload.get("reason"), 120),
        )
    elif name == "step.done":
        log.info("      result: step done")
    elif name == "step.done_revised":
        log.info("      result: step done (plan revised)")
    elif name == "step.rollback":
        log.info(
            "      ↶ rollback: step %s → before step %s (%s)",
            payload.get("from_step"),
            payload.get("to_step"),
            _short(payload.get("reason"), 80),
        )
        log.debug(
            "        rolled-back structural tactic: %s",
            _short(payload.get("structural_tactic"), 200),
        )
    elif name == "step.search_alignment":
        log.info(
            "      🔎 search alignment: %s — %s",
            payload.get("category"),
            _short(payload.get("detail"), 120),
        )
    elif name == "step.needs_plan_revision":
        log.info(
            "      ⤴ prove-agent escalated step %s to revise_idea: %s",
            payload.get("step"),
            _short(payload.get("reason"), 160),
        )
    elif name == "theorem.done":
        log.info("    theorem result: proved (%d tactic(s))", payload.get("tactics", 0))
    elif name == "theorem.giveup":
        log.info("    theorem result: gave up after %d iteration(s)", payload.get("iterations", 0))
    elif name == "file.compile_ok":
        log.info("  compile: ok  %s", payload.get("file"))
    elif name == "file.compile_failed":
        log.error("  compile: failed  %s", _short(payload.get("error"), 240))
    elif name == "prebuild.failed":
        err = payload.get("error", "") or ""
        log.error("  prebuild: failed")
        log.error("  %s", _short(err, 500))
    elif name == "file.patched":
        log.info(
            "  patch: %s -> %s",
            payload.get("theorem"),
            Path(payload.get("file", "")).name,
        )
    elif name == "skill.activated":
        skills = ", ".join(payload.get("skills") or [])
        log.info("      skills[%s]: %s", payload.get("agent"), skills)
        log.debug("      skill prompt tokens: %s", payload.get("tokens"))
    elif name == "skill.requested":
        if payload.get("kind") == "resource":
            items = ", ".join(f"{s}/{f}" for s, f in payload.get("resources", []))
            log.info("      skill resource requested[%s]: %s", payload.get("agent"), items)
        else:
            skills = ", ".join(payload.get("skills") or [])
            log.info("      skill load requested[%s]: %s", payload.get("agent"), skills)
    elif name == "skill.skipped":
        skills = ", ".join(payload.get("skills") or [])
        log.warning("      skill skipped[%s]: %s", payload.get("agent"), skills)
        for note in payload.get("notes") or []:
            log.debug("        skip note: %s", note)
    elif name == "memory.attached":
        log.debug(
            "      memory[%s]: attached %s chars",
            payload.get("agent"),
            payload.get("chars"),
        )
    elif name == "memory.extracted":
        log.info(
            "    memory: extracted %d candidate(s)",
            payload.get("count", 0),
        )
    else:
        log.debug("event %s: %s", name, payload)


def _pending_files(agent, explicit_file: str | None, func: str | None) -> list[Path]:
    if explicit_file:
        return [Path(explicit_file).resolve()]
    # ``pending_proof_files`` covers both ``*_proof_manual*.v`` (code proofs,
    # including numbered shards)
    # and ``*_strategy_proof.v`` (strategy proofs) — all files that may still
    # carry ``Admitted.`` lemmas.
    files = agent.project.pending_proof_files()
    if func:
        files = [f for f in files if agent.project.func_name_of(f) == func
                 or agent.project.func_name_of(f).endswith("/" + func)]
    return files


def _result_to_dict(r: ProofResult) -> dict:
    return {
        "file": r.file,
        "func": r.func,
        "file_compiles": r.file_compiles,
        "success": r.success,
        "error": r.error,
        "outcomes": [
            {
                "theorem": o.theorem,
                "status": o.status,
                "iterations": o.iterations,
                "tactics": len(o.tactics),
                "idea_path": o.idea_path,
                "error": o.error,
                "skills_activated": o.skills_activated,
                "rollbacks": getattr(o, "rollbacks", 0),
                "rollback_from_step": getattr(o, "rollback_from_step", 0),
                "rollback_to_step": getattr(o, "rollback_to_step", 0),
                "prove_escalations": getattr(o, "prove_escalations", 0),
            }
            for o in r.outcomes
        ],
    }


def _prove_escalation_stats(results: list[ProofResult]) -> dict:
    """Aggregate prove-agent ``NEEDS_PLAN_REVISION`` escalations.

    These are events where prove-agent (running in retry-mode) decided the
    failure was a plan-level issue and asked the orchestrator to replan
    instead of trying yet another tactic. The aggregate counters are useful
    when calibrating ``max_revise`` and when judging whether the
    idea-agent's plan quality is the bottleneck on a given run.
    """

    total = 0
    theorems_with_escalation = 0
    escalated_succeeded = 0
    escalated_failed = 0
    for r in results:
        for o in r.outcomes:
            count = getattr(o, "prove_escalations", 0) or 0
            total += count
            if count > 0:
                theorems_with_escalation += 1
                if o.status == "completed":
                    escalated_succeeded += 1
                else:
                    escalated_failed += 1
    rescue_rate = (
        escalated_succeeded / theorems_with_escalation
        if theorems_with_escalation
        else None
    )
    return {
        "total_escalations": total,
        "theorems_with_escalation": theorems_with_escalation,
        "escalated_succeeded": escalated_succeeded,
        "escalated_failed": escalated_failed,
        "rescue_rate": rescue_rate,
    }


def _rollback_stats(results: list[ProofResult]) -> dict:
    """Aggregate step-rollback telemetry across all theorems.

    The orchestrator currently allows at most one rollback per theorem, so
    ``total_rollbacks`` and ``theorems_with_rollback`` happen to coincide
    today. They are tracked as separate counters anyway so the summary
    output stays meaningful if multi-shot rollback is enabled later.
    """
    total_rollbacks = 0
    rolled_back_succeeded = 0
    rolled_back_failed = 0
    no_rollback_succeeded = 0
    no_rollback_failed = 0
    for r in results:
        for o in r.outcomes:
            count = getattr(o, "rollbacks", 0) or 0
            total_rollbacks += count
            done = o.status == "completed"
            if count > 0:
                if done:
                    rolled_back_succeeded += 1
                else:
                    rolled_back_failed += 1
            else:
                if done:
                    no_rollback_succeeded += 1
                else:
                    no_rollback_failed += 1
    rolled_back_total = rolled_back_succeeded + rolled_back_failed
    rescue_rate = (
        rolled_back_succeeded / rolled_back_total
        if rolled_back_total
        else None
    )
    return {
        "total_rollbacks": total_rollbacks,
        "theorems_with_rollback": rolled_back_total,
        "rolled_back_succeeded": rolled_back_succeeded,
        "rolled_back_failed": rolled_back_failed,
        "no_rollback_succeeded": no_rollback_succeeded,
        "no_rollback_failed": no_rollback_failed,
        "rescue_rate": rescue_rate,
    }


def main(argv: list[str] | None = None) -> int:
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument(
        "--file",
        help="Absolute path to a single *_proof_manual*.v or *_strategy_proof.v",
    )
    p.add_argument(
        "--func",
        help="Function name (matches <func>_proof_manual.v or strategy/<name>)",
    )
    p.add_argument("--config", help="YAML config override")
    p.add_argument("--verify-root", help="Override verify_root path")
    p.add_argument("--skip-prebuild", action="store_true",
                   help="Skip rebuilding Phase-3 dependencies")
    p.add_argument("--stop-on-failure", action="store_true",
                   help="Abort as soon as one file fails")
    p.add_argument("--dry-run", action="store_true",
                   help="Only list pending files, don't invoke agents")
    p.add_argument(
        "--parallel",
        type=int,
        default=None,
        help="Number of parallel agent stacks (overrides parallel.workers in config)",
    )
    p.add_argument(
        "--theorem-timeout",
        type=float,
        default=None,
        help="Per-theorem wall-clock limit in seconds (overrides eval.theorem_timeout)",
    )
    p.add_argument("--report", help="Write a JSON report to this path")
    p.add_argument(
        "--log-file",
        help="Write structured run logs to this file (default: <report>.log when --report is set)",
    )
    p.add_argument("--verbose", "-v", action="store_true")
    p.add_argument(
        "--no-progress",
        action="store_true",
        help="Disable the live proof progress bar (auto-disabled when stderr is not a TTY)",
    )
    args = p.parse_args(argv)

    # CLI overrides are propagated through the environment so that *spawned*
    # parallel worker processes (which re-read config on startup) see the same
    # values as the parent.
    import os as _os
    if args.parallel is not None:
        _os.environ["PROVER_PARALLEL_WORKERS"] = str(max(1, args.parallel))
    if args.theorem_timeout is not None:
        _os.environ["PROVER_EVAL_THEOREM_TIMEOUT"] = str(args.theorem_timeout)

    log_path = _setup_logging(args)
    started_at = _dt.datetime.now(_dt.UTC).isoformat(timespec="seconds")

    log.info("AdaSHiP batch run")
    log.info("  started: %s", started_at)
    if args.config:
        log.info("  config:  %s", Path(args.config).resolve())
    if args.report:
        log.info("  report:  %s", Path(args.report).resolve())
    if log_path:
        log.info("  log:     %s", log_path.resolve())
    log.info("")

    # The serial path drives the progress bar straight from orchestrator
    # events; ``_progress`` is a late-bound holder so the agent (built before
    # we know the theorem totals) can still reach the tracker.
    _progress: dict[str, ProgressTracker | None] = {"tracker": None}

    def _on_event(name: str, payload: dict) -> None:
        _log_event(name, payload)
        tracker = _progress["tracker"]
        if tracker is not None:
            _advance_progress(tracker, name, payload)

    agent = build_agent(
        config_path=Path(args.config) if args.config else None,
        verify_root=args.verify_root,
        on_event=_on_event,
    )
    files = _pending_files(agent, args.file, args.func)
    if not files:
        log.info("No proof files matched (*_proof_manual*.v / *_strategy_proof.v).")
        return 0

    log.info("Discovery")
    log.info("  manual file(s): %d", len(files))
    for f in files:
        log.info("  - %s", f)
    if args.dry_run:
        log.info("")
        log.info("Dry run only; no agents invoked.")
        return 0

    parallel_cfg = settings.get_parallel_config(
        Path(args.config) if args.config else None
    )
    workers = parallel_cfg["workers"]

    total_theorems = _count_pending_theorems(files)
    tracker = ProgressTracker(
        total_theorems,
        len(files),
        enabled=not args.no_progress,
    )
    _progress["tracker"] = tracker
    log.info("  pending theorem(s): %d", total_theorems)
    tracker.refresh()

    t0 = time.time()
    results: list[ProofResult] = []

    if workers > 1 and len(files) > 1:
        # ---- Parallel path: N isolated agent stacks ----
        from pipeline.parallel_runner import run_parallel

        mem_cfg = settings.get_memory_config(
            Path(args.config) if args.config else None
        )

        def _prebuild_one(f: Path) -> bool:
            if args.skip_prebuild:
                return True
            res = agent.pipeline.prebuild_dependencies(proof_path=f)
            return bool(getattr(res, "success", False))

        # Two-phase scheduling: prove strategy proofs first (code goals Require
        # the strategy modules), then the code/manual proofs. Each phase's
        # prebuild rebuilds the previous phase's freshly-proven .vo.
        if parallel_cfg["two_phase"]:
            strategy_files = [f for f in files if agent.project.is_strategy_proof(f)]
            manual_files = [f for f in files if not agent.project.is_strategy_proof(f)]
            phases = [p for p in (strategy_files, manual_files) if p]
        else:
            phases = [files]

        log.info("")
        log.info(
            "Parallel mode: %d worker(s), %d phase(s)%s",
            workers,
            len(phases),
            " (strategy → manual)" if len(phases) > 1 else "",
        )

        # Workers live in separate processes, so they report theorem/file
        # completions back through a Manager queue that a parent-side drain
        # thread feeds into the shared progress bar.
        from multiprocessing import Manager

        manager = Manager()
        progress_queue = manager.Queue()
        stop_drain = threading.Event()

        def _drain_progress() -> None:
            while not stop_drain.is_set():
                try:
                    kind, fields = progress_queue.get(timeout=0.2)
                except Exception:
                    continue
                if kind == "theorem":
                    tracker.theorem_result(str(fields.get("status", "")))
                elif kind == "file":
                    tracker.file_result()
            # Final flush of anything left after the last worker exits.
            while True:
                try:
                    kind, fields = progress_queue.get_nowait()
                except Exception:
                    break
                if kind == "theorem":
                    tracker.theorem_result(str(fields.get("status", "")))
                elif kind == "file":
                    tracker.file_result()

        drain_thread = threading.Thread(target=_drain_progress, daemon=True)
        drain_thread.start()
        try:
            results = run_parallel(
                phases=phases,
                workers=workers,
                config_path=Path(args.config) if args.config else None,
                verify_root=args.verify_root,
                base_memory_root=str(mem_cfg.get("root", "")),
                base_chroma_dir=str(mem_cfg.get("chroma_persist_dir", "")),
                seed_memory=parallel_cfg["seed_memory"],
                prebuild=not args.skip_prebuild,
                prebuild_fn=_prebuild_one,
                merge_memory_back=parallel_cfg["merge_memory_back"],
                log_level=logging.DEBUG if args.verbose else logging.INFO,
                progress_queue=progress_queue,
            )
        finally:
            stop_drain.set()
            drain_thread.join(timeout=3)
            try:
                manager.shutdown()
            except Exception:
                pass
        for r in results:
            log.info(
                "  file result: %s — %s",
                Path(r.file).name,
                "success" if r.success else "failed",
            )
    else:
        # ---- Serial path (original behaviour) ----
        for idx, f in enumerate(files, start=1):
            log.info("")
            log.info("File %d/%d", idx, len(files))
            log.info("  path: %s", f)
            r = agent.prove_file(f, skip_prebuild=args.skip_prebuild)
            results.append(r)
            tracker.file_result()
            log.info(
                "  file result: %s",
                "success" if r.success else "failed",
            )
            if not r.success and args.stop_on_failure:
                log.error("Stopping on first failure: %s", r.error or "theorem(s) failed")
                break

    tracker.close()
    elapsed = time.time() - t0
    succeeded = sum(1 for r in results if r.success)
    theorem_total = sum(len(r.outcomes) for r in results)
    theorem_done = sum(
        1 for r in results for o in r.outcomes if o.status == "completed"
    )
    rollback = _rollback_stats(results)
    prove_escalation = _prove_escalation_stats(results)
    log.info("")
    log.info("Summary")
    log.info("  elapsed:       %.1fs", elapsed)
    log.info("  files proved:  %d/%d", succeeded, len(results))
    log.info("  theorem done:  %d/%d", theorem_done, theorem_total)
    log.info(
        "  rollbacks:     %d (theorems w/ rollback: %d; rescued: %d, still failed: %d)",
        rollback["total_rollbacks"],
        rollback["theorems_with_rollback"],
        rollback["rolled_back_succeeded"],
        rollback["rolled_back_failed"],
    )
    if rollback["rescue_rate"] is not None:
        log.info(
            "  rollback rescue rate: %.0f%%",
            rollback["rescue_rate"] * 100,
        )
    log.info(
        "  prove escalations: %d (theorems w/ escalation: %d; rescued: %d, still failed: %d)",
        prove_escalation["total_escalations"],
        prove_escalation["theorems_with_escalation"],
        prove_escalation["escalated_succeeded"],
        prove_escalation["escalated_failed"],
    )
    if prove_escalation["rescue_rate"] is not None:
        log.info(
            "  prove escalation rescue rate: %.0f%%",
            prove_escalation["rescue_rate"] * 100,
        )

    if args.report:
        report_path = Path(args.report)
        report_path.parent.mkdir(parents=True, exist_ok=True)
        report_payload = {
            "started": started_at,
            "elapsed_seconds": round(elapsed, 3),
            "files_proved": succeeded,
            "files_total": len(results),
            "theorems_done": theorem_done,
            "theorems_total": theorem_total,
            "rollback": rollback,
            "prove_escalation": prove_escalation,
            "results": [_result_to_dict(r) for r in results],
        }
        report_path.write_text(
            json.dumps(report_payload, ensure_ascii=False, indent=2),
            encoding="utf-8",
        )
        log.info("  report file:   %s", report_path)
    if log_path:
        log.info("  log file:      %s", log_path)

    return 0 if succeeded == len(results) else 1


if __name__ == "__main__":
    sys.exit(main())
