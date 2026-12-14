"""File-backed storage for proof strategies (``ProofIdea``).

Each idea is persisted as a Markdown document with a YAML front-matter
block so that humans can read / edit the strategy and the agent can
round-trip it without ambiguity.  The on-disk layout is::

    <idea_root>/<func_name>/<theorem_name>.md

A single file captures:

* Theorem name, goal, status, attempt counter, and timestamps in
  YAML front-matter.
* A human-readable narrative of the proof strategy.
* A structured ``steps`` list — each entry has an index, a natural
  language description, the expected tactic family, the expected state
  change, and a rationale.  Steps can be appended / revised / marked
  completed as the orchestrator iterates.

The store deliberately stays close to plain text so that it remains
diffable and easy to inspect without extra tooling.
"""

from __future__ import annotations

import datetime as _dt
import json
import re
from dataclasses import dataclass, field, asdict
from pathlib import Path
from typing import Any, Iterable

import yaml

__all__ = ["ProofIdea", "ProofStep", "ProofHole", "IdeaStore"]


def _utc_timestamp() -> str:
    now = _dt.datetime.now(_dt.timezone.utc)
    return now.strftime("%Y-%m-%dT%H:%M:%SZ")


# ---------------------------------------------------------------------------
# Data classes
# ---------------------------------------------------------------------------


@dataclass
class ProofHole:
    """One ``admit`` hole in a CHiP proof skeleton (an independent subgoal).

    A hole is materialised in the skeleton as ``assert (name : proposition)
    by admit.`` so its *interface* (the exact Coq proposition it must prove)
    is machine-checked when the whole skeleton compiles with all holes
    admitted. ``prefix`` is the deterministic tactic script that must be
    replayed from ``rocq_start`` to reproduce the local context in which
    ``proposition`` is well-formed; the hole is then opened with
    ``assert (name : proposition).`` and only goal 1 (the proposition) is
    proved. ``proof_tactics`` is that focused proof (without the surrounding
    ``assert``), captured once the hole is discharged.
    """

    name: str                              # e.g. "H1"
    proposition: str                       # exact Coq prop text of the interface
    prefix: str = ""                       # tactic script replayed to reach the hole
    status: str = "pending"                # pending | completed | failed
    proof_tactics: list[str] = field(default_factory=list)
    depth: int = 0                         # recursion depth (0 = top-level hole)
    attempts: int = 0
    notes: str = ""
    # When a hole is itself recursively decomposed, the child holes are stored
    # here so the goal tree (and its partial progress) round-trips to disk.
    subholes: list["ProofHole"] = field(default_factory=list)

    @property
    def completed(self) -> bool:
        return self.status == "completed"

    def to_dict(self) -> dict[str, Any]:
        return {
            "name": self.name,
            "proposition": self.proposition,
            "prefix": self.prefix,
            "status": self.status,
            "proof_tactics": list(self.proof_tactics),
            "depth": self.depth,
            "attempts": self.attempts,
            "notes": self.notes,
            "subholes": [h.to_dict() for h in self.subholes],
        }

    @classmethod
    def from_dict(cls, d: dict[str, Any]) -> "ProofHole":
        return cls(
            name=str(d.get("name") or ""),
            proposition=str(d.get("proposition") or ""),
            prefix=str(d.get("prefix") or ""),
            status=str(d.get("status") or "pending"),
            proof_tactics=list(d.get("proof_tactics") or []),
            depth=int(d.get("depth") or 0),
            attempts=int(d.get("attempts") or 0),
            notes=str(d.get("notes") or ""),
            subholes=[cls.from_dict(x) for x in (d.get("subholes") or []) if isinstance(x, dict)],
        )


@dataclass
class ProofStep:
    """A single step in the natural-language proof strategy."""

    index: int
    description: str
    expected_tactic: str = ""
    expected_state_change: str = ""
    rationale: str = ""
    key_hints: list[str] = field(default_factory=list)
    related_failures: list[str] = field(default_factory=list)
    related_lemmas: list[str] = field(default_factory=list)
    status: str = "pending"          # pending | completed | revised | skipped
    actual_tactic: str = ""          # what prove-agent finally used
    revisions: list[str] = field(default_factory=list)
    notes: str = ""
    attempts: list[dict[str, Any]] = field(default_factory=list)
    # Optional: when the step is a "search lemma" plan, idea-plan fills the
    # exact informational query (``Search ... .`` / ``Check ... .`` /
    # ``Print ...``) here so prove-agent runs *that* string and idea-judge
    # can verify the actual tactic matches the plan. Empty string for any
    # non-search step. See skills/idea/resources/lemma-search-policy.md.
    search_query: str = ""

    def mark_completed(self, tactic: str) -> None:
        self.status = "completed"
        self.actual_tactic = tactic

    def revise(self, new_description: str, new_expected: str = "") -> None:
        if self.description:
            self.revisions.append(self.description)
        self.description = new_description
        if new_expected:
            self.expected_state_change = new_expected
        self.status = "revised"

    def memory_refs(self) -> tuple[str, ...]:
        refs: list[str] = []
        for ref in list(self.related_failures) + list(self.related_lemmas):
            if ref and ref not in refs:
                refs.append(ref)
        return tuple(refs)

    def add_attempt(self, **entry: Any) -> None:
        """Append one structured tactic/query attempt to this step.

        Values are kept JSON-serialisable and trimmed by the caller when
        needed. The attempt log is intentionally per-step so failed retries
        are not lost when a theorem never reaches ``final_proof``.
        """
        self.attempts.append(entry)

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)


@dataclass
class ProofIdea:
    """A persisted proof strategy for a single theorem."""

    theorem: str
    func: str = ""
    file: str = ""                   # .v file holding the theorem
    goal: str = ""                   # pretty-printed initial goal
    summary: str = ""                # 1–3 sentence high level sketch
    steps: list[ProofStep] = field(default_factory=list)
    status: str = "draft"            # draft | in_progress | completed | failed
    attempts: int = 0
    created_at: str = ""
    updated_at: str = ""
    notes: list[str] = field(default_factory=list)
    final_proof: str = ""            # assembled tactic script (set on success)
    # --- CHiP (Contract-checked Hierarchical Proving) fields ---
    # ``mode`` records how the theorem was tackled:
    #   ""       – legacy / not yet decided
    #   "direct" – simple theorem, proved by the linear step loop
    #   "chip"   – decomposed into a verified skeleton with admit-holes
    mode: str = ""
    # The interface-verified skeleton (compiles with every hole ``by admit``).
    skeleton: str = ""
    # The tactic tail that combines the holes to close the top goal.
    combinator: str = ""
    # Independent subgoals (holes) of the skeleton — the goal tree.
    holes: list[ProofHole] = field(default_factory=list)

    # ------------------------------------------------------------------
    # Mutators
    # ------------------------------------------------------------------

    def touch(self) -> None:
        now = _utc_timestamp()
        if not self.created_at:
            self.created_at = now
        self.updated_at = now

    def add_step(
        self,
        description: str,
        expected_tactic: str = "",
        expected_state_change: str = "",
        rationale: str = "",
        key_hints: list[str] | None = None,
        related_failures: list[str] | None = None,
        related_lemmas: list[str] | None = None,
        search_query: str = "",
    ) -> ProofStep:
        step = ProofStep(
            index=len(self.steps) + 1,
            description=description,
            expected_tactic=expected_tactic,
            expected_state_change=expected_state_change,
            rationale=rationale,
            key_hints=list(key_hints or []),
            related_failures=list(related_failures or []),
            related_lemmas=list(related_lemmas or []),
            search_query=search_query,
        )
        self.steps.append(step)
        self.touch()
        return step

    def current_step(self) -> ProofStep | None:
        for s in self.steps:
            if s.status != "completed":
                return s
        return None

    def pending_steps(self) -> list[ProofStep]:
        return [s for s in self.steps if s.status != "completed"]

    def hole_progress(self) -> tuple[int, int]:
        """Return ``(completed_holes, total_holes)`` over the whole goal tree.

        Used to report CHiP's *timeout salvage rate* — the fraction of a
        theorem's subgoals already discharged when it otherwise fails/times
        out. Leaf holes count; a hole recursively split into subholes counts
        by its subholes so partial progress deep in the tree is not lost.
        A completed hole counts all its subholes as done: when a nested
        decomposition fails the hole falls back to a direct proof, leaving
        the abandoned subholes behind.
        """

        def _count(holes: list[ProofHole]) -> tuple[int, int]:
            done = total = 0
            for h in holes:
                if h.subholes:
                    d, t = _count(h.subholes)
                    done += t if h.completed else d
                    total += t
                else:
                    total += 1
                    if h.completed:
                        done += 1
            return done, total

        return _count(self.holes)

    def log_note(self, msg: str) -> None:
        self.notes.append(f"[{_utc_timestamp()}] {msg}")
        self.touch()

    # ------------------------------------------------------------------
    # Serialisation
    # ------------------------------------------------------------------

    def to_metadata(self) -> dict[str, Any]:
        return {
            "theorem": self.theorem,
            "func": self.func,
            "file": self.file,
            "status": self.status,
            "attempts": self.attempts,
            "created_at": self.created_at,
            "updated_at": self.updated_at,
        }

    def to_markdown(self) -> str:
        meta = self.to_metadata()
        front = yaml.safe_dump(meta, sort_keys=False, allow_unicode=True).strip()
        body_lines: list[str] = [
            "---",
            front,
            "---",
            "",
            f"# 证明思路: {self.theorem}",
            "",
        ]
        if self.goal:
            body_lines.extend(
                [
                    "## 初始目标",
                    "",
                    "```coq",
                    self.goal.rstrip(),
                    "```",
                    "",
                ]
            )
        if self.summary:
            body_lines.extend(["## 总体思路", "", self.summary.strip(), ""])
        body_lines.append("## 分步策略")
        body_lines.append("")
        if not self.steps:
            body_lines.append("_（暂未生成分步策略）_")
            body_lines.append("")
        for step in self.steps:
            body_lines.append(
                f"### Step {step.index} — {step.status}"
            )
            body_lines.append("")
            body_lines.append(f"- **描述**: {step.description}")
            if step.expected_tactic:
                body_lines.append(
                    f"- **期望 tactic**: `{step.expected_tactic}`"
                )
            if step.expected_state_change:
                body_lines.append(
                    f"- **预期状态变化**: {step.expected_state_change}"
                )
            if step.search_query:
                body_lines.append(
                    f"- **search_query**: `{step.search_query}`"
                )
            if step.rationale:
                body_lines.append(f"- **理由**: {step.rationale}")
            if step.key_hints:
                body_lines.append("- **关键提示**:")
                for h in step.key_hints:
                    body_lines.append(f"  - {h}")
            if step.related_failures:
                body_lines.append("- **相关 failure memory**:")
                for ref in step.related_failures:
                    body_lines.append(f"  - `{ref}`")
            if step.related_lemmas:
                body_lines.append("- **相关 lemma memory**:")
                for ref in step.related_lemmas:
                    body_lines.append(f"  - `{ref}`")
            if step.actual_tactic and step.actual_tactic != step.expected_tactic:
                body_lines.append(
                    f"- **实际采用**: `{step.actual_tactic}`"
                )
            if step.revisions:
                body_lines.append("- **历史版本**:")
                for i, r in enumerate(step.revisions, 1):
                    body_lines.append(f"  {i}. {r}")
            if step.notes:
                body_lines.append(f"- **备注**: {step.notes}")
            if step.attempts:
                body_lines.append("- **尝试记录**:")
                for i, a in enumerate(step.attempts, 1):
                    kind = a.get("kind", "tactic")
                    status = a.get("status", "")
                    tactic = str(a.get("tactic") or a.get("query") or "").replace("\n", " ⏎ ")
                    if len(tactic) > 160:
                        tactic = tactic[:159].rstrip() + "…"
                    body_lines.append(f"  {i}. `{kind}` {status}: `{tactic}`")
                    if kind == "query":
                        # Surface the actual Rocq query output (clipped) so an
                        # empty search ("no output") is visible in the log and
                        # not mistaken for a productive lookup.
                        result = str(a.get("result") or "").strip()
                        if result:
                            result = result.replace("\n", " ⏎ ")
                            if len(result) > 240:
                                result = result[:239].rstrip() + "…"
                            body_lines.append(f"     - result: {result}")
                    err = str(a.get("error") or "").strip()
                    if err:
                        if len(err) > 240:
                            err = err[:239].rstrip() + "…"
                        body_lines.append(f"     - error: {err}")
                    verdict = str(a.get("verdict") or "").strip()
                    if verdict:
                        body_lines.append(f"     - verdict: {verdict}")
            body_lines.append("")

        if self.final_proof:
            body_lines.extend(
                [
                    "## 最终证明",
                    "",
                    "```coq",
                    self.final_proof.rstrip(),
                    "```",
                    "",
                ]
            )

        if self.notes:
            body_lines.append("## 运行日志")
            body_lines.append("")
            for n in self.notes:
                body_lines.append(f"- {n}")
            body_lines.append("")

        if self.mode == "chip" and (self.skeleton or self.holes):
            body_lines.append("## CHiP 目标树")
            body_lines.append("")
            if self.skeleton:
                body_lines.extend(
                    ["### 已验证骨架（洞 = admit）", "", "```coq", self.skeleton.rstrip(), "```", ""]
                )
            for h in self.holes:
                body_lines.append(f"### 洞 {h.name} — {h.status} (depth={h.depth})")
                body_lines.append("")
                body_lines.append("```coq")
                body_lines.append(h.proposition.rstrip())
                body_lines.append("```")
                if h.proof_tactics:
                    body_lines.append("- **已证明策略**:")
                    body_lines.append("  ```coq")
                    for tac in h.proof_tactics:
                        body_lines.append("  " + tac)
                    body_lines.append("  ```")
                if h.notes:
                    body_lines.append(f"- **备注**: {h.notes}")
                body_lines.append("")

        # --- machine-readable tail (so parse is lossless) ---
        payload = {
            "steps": [s.to_dict() for s in self.steps],
            "summary": self.summary,
            "goal": self.goal,
            "final_proof": self.final_proof,
            "notes": self.notes,
            "attempts": self.attempts,
            "mode": self.mode,
            "skeleton": self.skeleton,
            "combinator": self.combinator,
            "holes": [h.to_dict() for h in self.holes],
        }
        body_lines.append("<!--IDEA-JSON")
        body_lines.append(json.dumps(payload, ensure_ascii=False, indent=2))
        body_lines.append("IDEA-JSON-->")
        body_lines.append("")
        return "\n".join(body_lines)

    # ------------------------------------------------------------------
    # Deserialisation
    # ------------------------------------------------------------------

    @classmethod
    def from_markdown(cls, text: str) -> "ProofIdea":
        meta: dict[str, Any] = {}
        fm = re.match(r"^---\n(.*?)\n---\n(.*)$", text, re.S)
        body = text
        if fm:
            try:
                meta = yaml.safe_load(fm.group(1)) or {}
            except yaml.YAMLError:
                meta = {}
            body = fm.group(2)

        idea = cls(
            theorem=str(meta.get("theorem") or ""),
            func=str(meta.get("func") or ""),
            file=str(meta.get("file") or ""),
            status=str(meta.get("status") or "draft"),
            attempts=int(meta.get("attempts") or 0),
            created_at=str(meta.get("created_at") or ""),
            updated_at=str(meta.get("updated_at") or ""),
        )

        payload = _extract_idea_payload(body)
        if payload:
            idea.summary = payload.get("summary", "") or ""
            idea.goal = payload.get("goal", "") or ""
            idea.final_proof = payload.get("final_proof", "") or ""
            idea.notes = list(payload.get("notes") or [])
            idea.attempts = int(payload.get("attempts", idea.attempts) or idea.attempts)
            idea.mode = payload.get("mode", "") or ""
            idea.skeleton = payload.get("skeleton", "") or ""
            idea.combinator = payload.get("combinator", "") or ""
            idea.holes = [
                ProofHole.from_dict(h)
                for h in (payload.get("holes") or [])
                if isinstance(h, dict)
            ]
            idea.steps = [
                ProofStep(
                    index=int(s.get("index", i + 1)),
                    description=s.get("description", ""),
                    expected_tactic=s.get("expected_tactic", "") or "",
                    expected_state_change=s.get("expected_state_change", "") or "",
                    rationale=s.get("rationale", "") or "",
                    key_hints=list(s.get("key_hints") or []),
                    related_failures=list(s.get("related_failures") or []),
                    related_lemmas=list(s.get("related_lemmas") or []),
                    status=s.get("status", "pending") or "pending",
                    actual_tactic=s.get("actual_tactic", "") or "",
                    revisions=list(s.get("revisions") or []),
                    notes=s.get("notes", "") or "",
                    attempts=list(s.get("attempts") or []),
                    search_query=s.get("search_query", "") or "",
                )
                for i, s in enumerate(payload.get("steps") or [])
            ]
        return idea


def _extract_idea_payload(body: str) -> dict | None:
    m = re.search(r"<!--IDEA-JSON\s*(\{.*?\})\s*IDEA-JSON-->", body, re.S)
    if not m:
        return None
    try:
        return json.loads(m.group(1))
    except json.JSONDecodeError:
        return None


# ---------------------------------------------------------------------------
# Store
# ---------------------------------------------------------------------------


class IdeaStore:
    """Disk-backed store of ``ProofIdea`` documents.

    The store guarantees that saving is atomic (write-then-rename) and
    that filenames are filesystem-safe regardless of theorem names.
    """

    def __init__(self, root: str | Path):
        self.root = Path(root).expanduser().resolve()
        self.root.mkdir(parents=True, exist_ok=True)

    # ------------------------------------------------------------------
    # Path helpers
    # ------------------------------------------------------------------

    def path_for(self, func: str, theorem: str) -> Path:
        safe_func = _sanitize(func) or "_general"
        safe_thm = _sanitize(theorem) or "theorem"
        folder = self.root / safe_func
        folder.mkdir(parents=True, exist_ok=True)
        return folder / f"{safe_thm}.md"

    def exists(self, func: str, theorem: str) -> bool:
        return self.path_for(func, theorem).exists()

    # ------------------------------------------------------------------
    # CRUD
    # ------------------------------------------------------------------

    def load(self, func: str, theorem: str) -> ProofIdea | None:
        p = self.path_for(func, theorem)
        if not p.exists():
            return None
        try:
            return ProofIdea.from_markdown(p.read_text(encoding="utf-8"))
        except Exception:
            return None

    def save(self, idea: ProofIdea) -> Path:
        idea.touch()
        path = self.path_for(idea.func, idea.theorem)
        tmp = path.with_suffix(path.suffix + ".tmp")
        tmp.write_text(idea.to_markdown(), encoding="utf-8")
        tmp.replace(path)
        return path

    def list_all(self) -> Iterable[Path]:
        return sorted(self.root.rglob("*.md"))

    def delete(self, func: str, theorem: str) -> bool:
        p = self.path_for(func, theorem)
        if p.exists():
            p.unlink()
            return True
        return False


# ---------------------------------------------------------------------------
# Helpers
# ---------------------------------------------------------------------------


_SAFE_RE = re.compile(r"[^A-Za-z0-9._\-]+")


def _sanitize(name: str) -> str:
    name = (name or "").strip()
    return _SAFE_RE.sub("_", name)
