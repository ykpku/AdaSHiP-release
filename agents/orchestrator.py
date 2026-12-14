"""Orchestrator — drives the idea / prove agents against rocq-mcp.

High-level algorithm for a single theorem::

    idea-agent: generate plan (saved to idea store)
    rocq-mcp:   rocq_start(file, theorem)  -> initial state
    while not proof_finished and budgets remaining:
        step = idea.current_step()
        tac  = prove-agent.next_tactic(step, state)
        new_state = rocq-mcp.rocq_check(tac, from_state=state.id)
        judgment = idea-agent.evaluate(step, state, new_state, tac)
        match judgment.verdict:
            "match"         -> mark step done, state = new_state
            "accept_diff"   -> apply revision, mark done, state = new_state
            "revise_idea"   -> apply revision, state stays
            "retry_tactic"  -> state stays, record failure, prove-agent retries

On completion, the orchestrator:

* collects the final ``proof_tactics`` list from rocq-mcp,
* rewrites the ``*_proof_manual.v`` file — replacing ``Admitted.`` for
  that lemma with ``Proof. <tactics> Qed.`` (preserving other lemmas);
* persists the finalised :class:`~storage.idea_store.ProofIdea` with
  status ``"completed"``.
"""

from __future__ import annotations

import logging
import queue
import re
import copy
import threading
import time
from collections.abc import Iterable
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Callable

from agents.idea_agent import IdeaAgent, IdeaJudgment
from agents.prove_agent import ProveAgent, TacticSuggestion
from agents.decomposer import (
    Decomposer,
    assemble_skeleton_proof,
    parse_skeleton,
)
from memory.manager import MemoryManager
from memory.models import MemoryQuery
from mcp_client.rocq_client import ProofState, RocqMCPClient, RocqMCPError
from pipeline.compiler import VerifyPipeline, VerificationProject
from storage.idea_store import IdeaStore, ProofHole, ProofIdea, ProofStep
from tools.proof_tools import (
    build_lib_lemma_index,
    extract_admitted_lemma_names,
    extract_admitted_targets,
    extract_lemma_definitions,
    strip_proof_of,
)

log = logging.getLogger(__name__)

__all__ = ["Orchestrator", "ProofResult", "TheoremOutcome"]


# ---------------------------------------------------------------------------
# Results
# ---------------------------------------------------------------------------


@dataclass
class TheoremOutcome:
    """Per-theorem result recorded by :meth:`Orchestrator.prove_theorem`."""

    theorem: str
    status: str                      # completed | failed | skipped
    iterations: int = 0
    tactics: list[str] = field(default_factory=list)
    idea_path: str = ""
    error: str = ""
    # Skill telemetry (set by orchestrator after the loop).
    skills_activated: list[str] = field(default_factory=list)
    skills_load_requests: list[str] = field(default_factory=list)
    skills_resource_requests: list[tuple[str, str]] = field(default_factory=list)
    # Step-rollback telemetry. Currently the orchestrator allows at most one
    # rollback per theorem, so this is effectively a 0/1 indicator, but the
    # field is an int so future multi-shot rollback experiments don't change
    # the schema. ``rollback_from_step`` and ``rollback_to_step`` record the
    # most recent rollback (if any) for offline analysis of whether the
    # mechanism actually rescued the proof.
    rollbacks: int = 0
    rollback_from_step: int = 0
    rollback_to_step: int = 0
    # ``prove_escalations`` counts how many times prove-agent emitted a
    # ``NEEDS_PLAN_REVISION`` signal during this theorem (i.e. it gave up at
    # the tactic level and asked the orchestrator to replan). Useful as a
    # calibration signal for ``max_revise`` and for spotting plan-design
    # weaknesses in idea-agent.
    prove_escalations: int = 0


# ---------------------------------------------------------------------------
# Session-level skill tracking (per theorem)
# ---------------------------------------------------------------------------


@dataclass
class _SkillSession:
    """Per-theorem skill bookkeeping.

    The session:

    * remembers every skill that was activated at least once (used for
      analytics + de-duplicated logging);
    * holds a queue of explicit ``<load_skill>`` / ``<load_resource>``
      requests emitted by an agent in turn N, to be honoured in turn N+1;
    * counts activations to surface "churn" (a skill activating dozens
      of times in one theorem usually indicates trigger pollution).
    """

    activated_ever: set[str] = field(default_factory=set)
    activation_counts: dict[str, int] = field(default_factory=dict)
    pending_force_load: dict[str, set[str]] = field(default_factory=dict)
    pending_resources: dict[str, list[tuple[str, str]]] = field(default_factory=dict)

    def record_activations(self, agent: str, names: tuple[str, ...]) -> list[str]:
        """Mark ``names`` as activated for ``agent`` in the latest call.

        Returns the subset that's *new* (never activated before in this
        theorem session) so the orchestrator can emit a fine-grained
        ``skill.activated`` event without spamming on every turn.
        """
        new: list[str] = []
        for n in names:
            self.activation_counts[n] = self.activation_counts.get(n, 0) + 1
            if n not in self.activated_ever:
                self.activated_ever.add(n)
                new.append(n)
        return new

    def queue_load_skills(self, agent: str, names: tuple[str, ...]) -> None:
        if not names:
            return
        self.pending_force_load.setdefault(agent, set()).update(names)

    def queue_resources(
        self, agent: str, items: tuple[tuple[str, str], ...]
    ) -> None:
        if not items:
            return
        bucket = self.pending_resources.setdefault(agent, [])
        for it in items:
            if it not in bucket:
                bucket.append(it)

    def consume_force_load(self, agent: str) -> set[str]:
        return self.pending_force_load.pop(agent, set())

    def consume_resources(self, agent: str) -> list[tuple[str, str]]:
        return self.pending_resources.pop(agent, [])


@dataclass
class _AttemptCacheEntry:
    kind: str
    status: str
    text: str
    error: str = ""
    result: str = ""
    verdict: str = ""


class _AttemptCache:
    """Short-lived per-step cache that blocks exact duplicate attempts."""

    def __init__(self, step: ProofStep) -> None:
        self._seen: dict[tuple[str, str], _AttemptCacheEntry] = {}
        for attempt in step.attempts:
            kind = str(attempt.get("kind") or "tactic")
            text = str(attempt.get("query") or attempt.get("tactic") or "").strip()
            if not text:
                continue
            if kind not in {"query", "tactic"}:
                continue
            self.record(
                kind=kind,
                text=text,
                status=str(attempt.get("status") or ""),
                error=str(attempt.get("error") or ""),
                result=str(attempt.get("result") or ""),
                verdict=str(attempt.get("verdict") or ""),
            )

    def get(self, *, kind: str, text: str) -> _AttemptCacheEntry | None:
        return self._seen.get((kind, _normalise_attempt_text(text)))

    def record(
        self,
        *,
        kind: str,
        text: str,
        status: str,
        error: str = "",
        result: str = "",
        verdict: str = "",
    ) -> None:
        key = (kind, _normalise_attempt_text(text))
        if key[1]:
            self._seen[key] = _AttemptCacheEntry(
                kind=kind,
                status=status,
                text=text,
                error=error,
                result=result,
                verdict=verdict,
            )


_QUERY_CMD_RE = re.compile(r"^\s*(Search|Check|Print|About|Locate)\b", re.I)
_COQ_DECL_RE = re.compile(
    r"^\s*(Lemma|Theorem|Corollary|Proposition|Fact|Remark|Definition|Fixpoint)\s+"
    r"([A-Za-z_][A-Za-z0-9_']*)\b"
)
_COQ_DECL_STOP_RE = re.compile(
    r"^\s*(Proof|Qed|Defined|Admitted|Next\s+Obligation)\b"
)


def _is_query_fragment(tactic: str) -> bool:
    """Return True when a fragment is informational, not proof-state changing."""
    text = (tactic or "").strip()
    if not text:
        return False
    if re.search(r"\.\s*(intros?|apply|eapply|rewrite|destruct|split|exists|"
                 r"sep_|entailer|cancel|simpl|cbn|lia|auto|reflexivity)\b",
                 text, re.I):
        return False
    # Accept multiple query sentences in one block. Reject if any sentence is
    # a real tactic so we do not accidentally skip proof execution.
    parts = [p.strip() for p in re.split(r"\.\s*(?:\n|$)", text) if p.strip()]
    return bool(parts) and all(_QUERY_CMD_RE.match(p) for p in parts)


def _normalise_attempt_text(text: str) -> str:
    """Canonicalise tactic/query text for exact-loop detection."""
    stripped = (text or "").strip()
    stripped = re.sub(r"\s+", " ", stripped)
    stripped = re.sub(r"\s*\.\s*", ". ", stripped)
    return stripped.strip()


def _duplicate_attempt_message(entry: _AttemptCacheEntry) -> str:
    pieces = [
        f"This exact {entry.kind} was already tried in the current step/state.",
        f"previous_status={entry.status}",
    ]
    if entry.verdict:
        pieces.append(f"previous_verdict={entry.verdict}")
    if entry.error:
        pieces.append("previous_error:\n" + _clip(entry.error, limit=4000))
    if entry.result:
        pieces.append("previous_result:\n" + _clip(entry.result, limit=8000))
    pieces.append("Do not repeat it; choose a different tactic/query.")
    return "\n\n".join(pieces)


def _split_query_fragment(tactic: str) -> list[str]:
    """Split a block of informational commands into individual queries."""
    text = (tactic or "").strip()
    parts = [p.strip() for p in re.split(r"\.\s*(?:\n|$)", text) if p.strip()]
    return [p + "." for p in parts if _QUERY_CMD_RE.match(p)]


def _clip(text: object, limit: int = 4000) -> str:
    s = str(text or "")
    return s if len(s) <= limit else s[:limit] + f"\n... (truncated, {len(s)} chars total)"


# Markers that a ``Search``/``Check``/``Print`` returned nothing useful. The
# query block renders each fragment as ``"$ <command>\n<body>"``; an empty
# result body is reported as ``(no output)`` by the rocq-mcp / local fallback.
_EMPTY_QUERY_MARKERS = (
    "(no output)",
    "no matching",
    "nothing to display",
    "no results",
)

# After this many *consecutive* searches that all return no output, the
# orchestrator stops asking the planner for yet another keyword variation and
# forces a strategy switch away from the search route.
_MAX_CONSECUTIVE_EMPTY_SEARCHES = 2

# Upper bound on how many distinct successful-query results are kept as stable,
# replan-surviving context for prove-agent / idea-agent. Bounds prompt growth.
_MAX_QUERY_KNOWLEDGE = 8


def _query_output_is_empty(query_text: str) -> bool:
    """Best-effort: did a Search/Check/Print return no useful results?

    ``query_text`` aggregates one or more query fragments, each rendered as
    ``"$ <command>\n<body>"``. We drop the echoed ``$ <command>`` lines and
    decide the result is empty when nothing but whitespace or an explicit
    "no output" marker remains. A single real result line means the search
    was productive.
    """
    text = (query_text or "").strip()
    if not text:
        return True
    real_lines: list[str] = []
    for line in text.splitlines():
        if line.lstrip().startswith("$ "):
            continue
        if not line.strip():
            continue
        low = line.lower()
        if any(marker in low for marker in _EMPTY_QUERY_MARKERS):
            continue
        real_lines.append(line)
    return not real_lines


# A ``Search`` restricted to one bare (possibly qualified) constant name.
# Only this shape gets the automatic ``Print`` fallback below: multi-term or
# pattern searches being empty carries no "wrapper definition" signal.
_BARE_SEARCH_IDENT_RE = re.compile(
    r"^\s*Search\s+([A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*)\s*\.?\s*$"
)


def _bare_search_identifier(query: str) -> str:
    """Return the constant of a single-identifier ``Search c.`` query, else ``""``."""
    m = _BARE_SEARCH_IDENT_RE.match(query or "")
    return m.group(1) if m else ""


def _abandon_search_replan_reason(empty_queries: "list[str]") -> str:
    """Replan instruction injected once the search route is exhausted.

    Domain-agnostic on purpose: it only states the *facts* (which queries
    returned nothing) and the generic policy (stop searching the same family,
    switch strategy / plan a new lemma). The concrete proof route for a given
    goal family (e.g. the safeExec H-first + ``safeExec_proequiv`` close) lives
    in the planning skill, not here — hardcoding one family's tactics would
    overfit and mislead the planner on every other kind of goal.
    """
    listing = "\n".join(f"  - {q}" for q in empty_queries) or "  (无)"
    return (
        "以下 Search/Check/Print 查询都已执行过且**全部没有任何结果**（no output）：\n"
        f"{listing}\n"
        "继续换关键词搜索同一族 lemma 不会带来新信息，请**立即停止搜索路线**，"
        "并按规划 skill 中「缺 lemma 时的处理」做策略切换，二选一：\n"
        "1) 重新审视当前 proof state 和已有假设，找一条**不依赖这些缺失 lemma** "
        "的证明路线（例如复用上下文中已与目标同形/可改造成目标形态的假设、用现有 "
        "rewrite/destruct/自动化 tactic 收尾，或对目标做与已有假设一致的等价变换）；\n"
        "2) 若确实必须有一个当前不存在的 lemma，则规划**新增辅助 lemma**"
        "（给出 name / location / statement / purpose），而不是继续让 prove-agent "
        "重复无结果的搜索。\n"
        "禁止再保留任何重复同族 search_query 的步骤。"
    )


# Tactics that introduce a *new* structural commitment (a fresh hypothesis or
# subgoal that the proof then has to discharge from zero). When a later step
# is stuck after repeated revisions, rolling back to *before* one of these
# committed steps is often the only way to escape — the root cause is usually
# that the structural commitment was wrong (e.g. asserting a new safeExec
# subgoal that requires nonexistent low-level lemmas to discharge).
#
# Deliberately *not* listed: ``apply ... in H`` / ``eapply ... in H as`` and
# ``rewrite ... in H``. Those are *destructuring* tactics — they refine an
# existing assumption and are the GOOD direction for safeExec-style proofs;
# rolling back from them is usually wrong.
_STRUCTURAL_TACTIC_RE = re.compile(
    r"\b(?:assert\s*\(|pose\s+proof\b|enough\s*\(|set\s*\()",
    re.IGNORECASE,
)


def _is_structural_tactic(tactic: str) -> bool:
    return bool(_STRUCTURAL_TACTIC_RE.search(tactic or ""))


# Tactics that tend to *collapse* the proof state — they discharge / rewrite /
# split the goal in a way that can silently drop the hypotheses or pure-fact
# preconditions (``[| .. |]`` / safeExec assumptions) a later step still needs.
# Used only as a *secondary* rollback-target heuristic; the primary selector is
# the state-comparison check (``_state_lost_information``), which does not rely
# on tactic text at all.
_COLLAPSE_TACTIC_RE = re.compile(
    r"\b(?:entailer\s*!|pre_process\w*|sep_apply|Intros\b|intros\b|"
    r"destruct\b|inversion\b|clear\b|subst\b)",
    re.IGNORECASE,
)


def _is_collapse_tactic(tactic: str) -> bool:
    return bool(_COLLAPSE_TACTIC_RE.search(tactic or ""))


# Phrasing the idea-agent uses when it (implicitly) concludes the *current
# route* is doomed and an earlier commitment must be undone. Repeated hits are
# treated as an implicit rollback request even if the model did not pick the
# explicit ``request_rollback`` verdict.
_UNPROVABLE_RE = re.compile(
    r"(无法证明|不可证|证不出|走错|走偏|前件丢失|前提丢失|信息(?:已)?丢失|"
    r"必须回退|需要回退|应回退|回滚|死路|unprovable|dead\s*end|cannot\s+be\s+proved)",
    re.IGNORECASE,
)


def _looks_unprovable(reason: str) -> bool:
    return bool(_UNPROVABLE_RE.search(reason or ""))


# Regex for VST/SL "pure fact" separating-conjunction preconditions: ``[| P |]``.
_PURE_FACT_RE = re.compile(r"\[\|(.+?)\|\]", re.DOTALL)
# A hypothesis line looks like ``name : type`` (allow several names).
_HYP_LINE_RE = re.compile(r"^\s*[\w'.,\s]+:\s*\S")
# Goal separator emitted by rocq-mcp: ``|-`` or a ``=====`` rule.
_GOAL_SEP_RE = re.compile(r"(?m)^\s*(?:\|-|=====+)")


def _proof_state_metrics(state: "ProofState | None") -> dict:
    """Cheap, text-based fingerprint of a proof state for loss detection.

    Returns hypothesis count, the set of normalised ``[| .. |]`` pure facts,
    and a count of ``safeExec`` occurrences. Used to decide whether executing
    a step *lost* information the proof later needs.
    """
    text = (getattr(state, "goals", "") or "") if state is not None else ""
    if not text.strip():
        return {"hyp": 0, "facts": frozenset(), "safeexec": 0}
    # Restrict the hypothesis count to the first goal's context block.
    first_goal = re.split(r"(?m)^\s*Goal\s+\d+\s*:", text)[0] or text
    sep = _GOAL_SEP_RE.search(first_goal)
    hyp_section = first_goal[: sep.start()] if sep else first_goal
    hyp_count = sum(1 for ln in hyp_section.splitlines() if _HYP_LINE_RE.match(ln))
    facts = frozenset(
        _normalise_query_string(m) for m in _PURE_FACT_RE.findall(text)
    )
    safeexec = len(re.findall(r"\bsafeExec\b", text))
    return {"hyp": hyp_count, "facts": facts, "safeexec": safeexec}


def _state_lost_information(
    before: "ProofState | None", after: "ProofState | None"
) -> bool:
    """Heuristic: did the transition ``before -> after`` collapse the context?

    Conservative on purpose (we only want to roll back when there is a *clear*
    loss): a sharp hypothesis drop, the disappearance of a majority of
    ``[| .. |]`` pure-fact preconditions, or the loss of all safeExec
    assumptions while the context also shrank.
    """
    b = _proof_state_metrics(before)
    a = _proof_state_metrics(after)
    # Sharp hypothesis drop (at least halved, from a non-trivial context).
    if b["hyp"] >= 3 and a["hyp"] <= b["hyp"] // 2:
        return True
    # Lost a majority of distinct pure-fact preconditions.
    if len(b["facts"]) >= 2:
        lost = b["facts"] - a["facts"]
        if len(lost) >= max(2, (len(b["facts"]) + 1) // 2):
            return True
    # Lost every safeExec assumption while the context also shrank.
    if b["safeexec"] >= 1 and a["safeexec"] == 0 and a["hyp"] < b["hyp"]:
        return True
    return False


# Information-query commands: prove-agent uses them to look up lemma names /
# definitions / signatures without committing a real proof step. They appear
# alone in the agent's tactic output and are recognised by their leading
# keyword. ``Search`` matches both the raw form and ``SearchPattern`` /
# ``SearchAbout`` variants.
_QUERY_PREFIX_RE = re.compile(
    r"^\s*(?:Search(?:About|Pattern)?|Check|Print|About|Locate)\b",
    re.IGNORECASE,
)


def _is_query_tactic(tactic: str) -> bool:
    return bool(_QUERY_PREFIX_RE.match(tactic or ""))


def _normalise_query_string(s: str) -> str:
    """Collapse whitespace and strip outer punctuation for query comparison.

    Two query strings are considered equivalent when this normalised form
    matches; this is intentionally lenient about trailing dots and
    multi-space typos that would otherwise force prove-agent to be
    byte-identical to ``search_query``.
    """
    s = (s or "").strip()
    s = re.sub(r"\s+", " ", s)
    return s.rstrip(". \t").lower()


def _search_query_alignment(
    *, search_query: str, tactic: str
) -> tuple[str, str]:
    """Compare the planned ``search_query`` to prove-agent's actual tactic.

    Returns a ``(category, detail)`` pair, where ``category`` is one of:

    - ``"ok_no_query_step"`` — step has no ``search_query`` and prove-agent
      did *not* issue a query; nothing to do.
    - ``"ok_query_match"`` — step's ``search_query`` matches what prove-agent
      submitted (after normalisation).
    - ``"unplanned_query"`` — step's ``search_query`` is empty but
      prove-agent issued a query anyway. Hint: plan probably missed a
      "search" step.
    - ``"missing_query"`` — step's ``search_query`` is non-empty but
      prove-agent did *not* submit a query at all.
    - ``"mismatched_query"`` — step's ``search_query`` is non-empty,
      prove-agent did issue a query, but the two differ after normalisation.

    ``detail`` is a short human-readable description for telemetry / hints.
    """
    sq = (search_query or "").strip()
    tac = (tactic or "").strip()
    tactic_is_query = _is_query_tactic(tac)
    if not sq:
        if tactic_is_query:
            return (
                "unplanned_query",
                "plan 没规划搜索这一步，但 prove-agent 主动发起了信息查询",
            )
        return ("ok_no_query_step", "")
    if not tactic_is_query:
        return (
            "missing_query",
            f"step 规划了 search_query={sq!r}，但 prove-agent 没有发起查询命令",
        )
    if _normalise_query_string(sq) == _normalise_query_string(tac):
        return ("ok_query_match", "search_query 与 prove-agent 输出一致")
    return (
        "mismatched_query",
        (
            f"search_query={sq!r} 与 prove-agent 实际查询不等价；"
            f"实际={tac!r}"
        ),
    )


@dataclass
class _SubgoalSpec:
    """Parameters that turn ``_prove_single_theorem`` into a subgoal prover.

    Used by CHiP to discharge one skeleton hole with the *full* proving
    system (idea-agent plan → prove-agent tactic → judge → replan/rollback,
    with skills, memory, attempt cache and search dedup) instead of the old
    lightweight focused loop. The spec describes how to reach the subgoal
    inside the theorem's rocq session and which budgets apply.
    """

    name: str                      # hole name, e.g. "Hchip3"
    proposition: str               # exact Coq proposition of the hole
    prefix: str                    # tactic script replayed to reach the hole
    context_blocks: dict[str, str] = field(default_factory=dict)
    max_steps: int = 60            # overrides eval.max_steps_per_theorem
    max_retry: int = 8             # overrides eval.max_tactic_retries
    max_revise: int = 3            # overrides eval.max_idea_revisions
    deadline: float | None = None  # shared monotonic deadline (chip theorem)


@dataclass
class ProofResult:
    """Aggregate result of :meth:`Orchestrator.prove_file`."""

    file: str
    func: str
    outcomes: list[TheoremOutcome] = field(default_factory=list)
    file_compiles: bool = False
    error: str = ""

    @property
    def success(self) -> bool:
        if not self.outcomes:
            return self.file_compiles
        return self.file_compiles and all(
            o.status == "completed" for o in self.outcomes
        )


# ---------------------------------------------------------------------------
# Orchestrator
# ---------------------------------------------------------------------------


class Orchestrator:
    """Coordinates ``IdeaAgent``, ``ProveAgent``, and ``rocq-mcp``."""

    def __init__(
        self,
        *,
        idea_agent: IdeaAgent,
        prove_agent: ProveAgent,
        pipeline: VerifyPipeline,
        idea_store: IdeaStore,
        rocq_config: dict,
        eval_config: dict,
        memory_manager: MemoryManager | None = None,
        on_event: Callable[[str, dict], None] | None = None,
        decomposer: Decomposer | None = None,
        chip_config: dict | None = None,
        hole_client_factory: Callable[[], Any] | None = None,
    ) -> None:
        self.idea_agent = idea_agent
        self.prove_agent = prove_agent
        self.pipeline = pipeline
        self.project: VerificationProject = pipeline.project
        self.store = idea_store
        self._rocq_config = rocq_config
        self._eval = eval_config
        self.memory = memory_manager
        self._on_event = on_event or (lambda _e, _p: None)
        self.decomposer = decomposer
        self._chip = dict(chip_config or {})
        # Parallel-hole support: each worker thread owns a dedicated rocq-mcp
        # client (session isolation); the factory is overridable for tests.
        self._hole_client_factory = hole_client_factory
        # Guards the *shared* chip parent idea (multiple hole workers mutate
        # holes on the same ProofIdea and persist it after every hole).
        self._idea_lock = threading.RLock()
        # Serialises memory-manager access (prefetch/attach/extract) — the
        # memory stack is not designed for concurrent writers.
        self._memory_lock = threading.RLock()

    # ------------------------------------------------------------------
    # File-level entrypoint
    # ------------------------------------------------------------------

    def prove_file(
        self,
        manual_path: Path,
        *,
        skip_prebuild: bool = False,
        only_theorems: list[str] | None = None,
    ) -> ProofResult:
        func = self.project.func_name_of(manual_path)
        result = ProofResult(file=str(manual_path), func=func)

        if not skip_prebuild:
            self._emit("prebuild.start", {"func": func})
            prebuild = self.pipeline.prebuild_dependencies(proof_path=manual_path)
            if not prebuild.success:
                result.error = (
                    "Pre-build of Phase-3 dependencies failed:\n"
                    f"{prebuild.stderr[:2000]}"
                )
                self._emit("prebuild.failed", {"error": result.error})
                return result
            self._emit("prebuild.done", {"func": func})

        manual_text = manual_path.read_text(encoding="utf-8")
        targets = extract_admitted_targets(manual_text)
        if only_theorems:
            targets = [(f, s) for f, s in targets if f in only_theorems]
        theorems = [f for f, _ in targets]
        short_by_full = {f: s for f, s in targets}
        if not theorems:
            final = self.pipeline.compile_coq_file(str(manual_path))
            result.file_compiles = final.success
            if not final.success:
                result.error = (
                    "Manual file has no Admitted targets but failed to compile:\n"
                    + (final.stderr[:2000] or "(no stderr)")
                )
                self._emit("file.compile_failed", {"error": result.error})
            else:
                self._emit("file.compile_ok", {"file": str(manual_path)})
            return result

        self._emit(
            "file.start",
            {"file": str(manual_path), "theorems": theorems},
        )

        context_cache = self._build_file_context(
            manual_path, theorems, short_by_full
        )
        max_final_repairs = int(self._eval.get("max_final_compile_repairs", 1))

        with RocqMCPClient.launch(
            self._rocq_config, workspace=str(self.project.verify_root)
        ) as client:
            for theorem in theorems:
                outcome = self._prove_theorem(
                    client=client,
                    manual_path=manual_path,
                    func=func,
                    theorem=theorem,
                    context=context_cache,
                )
                result.outcomes.append(outcome)
                if outcome.status == "completed":
                    self._rewrite_admitted_with_proof(
                        manual_path, theorem, outcome.tactics
                    )
                else:
                    result.error = outcome.error
                    self._emit(
                        "file.continue_after_failed_theorem",
                        {
                            "file": str(manual_path),
                            "theorem": theorem,
                            "status": outcome.status,
                            "error": (outcome.error or "")[:600],
                        },
                    )
                    # A theorem-level failure must not discard the remaining
                    # independent targets in this file.  Keep the failed
                    # theorem as Admitted and continue collecting any proofs
                    # that can still be completed later in the file.
                    continue

        # Final sanity check: did the patched file still compile?
        final = self.pipeline.compile_coq_file(str(manual_path))
        result.file_compiles = final.success
        if not final.success:
            result.error = (
                "Manual file failed to compile after patching:\n"
                + (final.stderr[:2000] or "(no stderr)")
            )
            repaired = self._repair_final_compile_failure(
                manual_path=manual_path,
                func=func,
                result=result,
                context_cache=context_cache,
                max_repairs=max_final_repairs,
            )
            if repaired:
                return result
            self._emit("file.compile_failed", {"error": result.error})
        else:
            self._emit("file.compile_ok", {"file": str(manual_path)})
        return result

    def _repair_final_compile_failure(
        self,
        *,
        manual_path: Path,
        func: str,
        result: ProofResult,
        context_cache: dict,
        max_repairs: int,
    ) -> bool:
        """Repair theorems whose patched proofs fail the final ``coqc``.

        The interactive rocq session can accept a script that batch ``coqc``
        later rejects (incomplete proof, duplicated tail, leaked ``admit``,
        ...).  For each failing theorem, reset its proof body to a bare
        ``Admitted.`` (the last known-loadable state), then — while the repair
        budget lasts — re-prove it from scratch and re-patch the full new
        script.  The interactive session always restarts from the theorem's
        initial goal, so the old prefix must never be kept and appended to:
        doing so duplicates the script.

        Whatever happens, this method only returns with the file in a
        compilable state (broken theorems stay ``Admitted.``): downstream
        files ``Require Import`` these proofs, so a broken file on disk stalls
        the whole project.
        """
        if not result.error:
            return False
        error = result.error
        repairs_left = max(0, max_repairs)
        handled = False
        # Bounded by the number of theorems in the file: every iteration
        # either makes the file compile or admits one more broken theorem.
        for _ in range(50):
            text = manual_path.read_text(encoding="utf-8")
            theorem = _locate_failing_theorem(error, text)
            if not theorem:
                break
            reverted, changed = _reset_theorem_to_admitted(text, theorem)
            if not changed:
                break
            manual_path.write_text(reverted, encoding="utf-8")
            handled = True
            self._emit(
                "file.final_repair.start",
                {"theorem": theorem, "repairs_left": repairs_left},
            )

            outcome = None
            if repairs_left > 0:
                repairs_left -= 1
                repair_context = dict(context_cache)
                repair_context["final_compile_error"] = error
                repair_context["repair_instruction"] = (
                    "The previous script for this theorem was accepted "
                    "interactively but failed the final coqc compilation. Its "
                    "proof has been reset to Admitted. Re-prove the theorem "
                    "from scratch; the compile error above is diagnostic "
                    "context, not a goal to continue from."
                )
                with RocqMCPClient.launch(
                    self._rocq_config, workspace=str(self.project.verify_root)
                ) as client:
                    outcome = self._prove_single_theorem(
                        client=client,
                        manual_path=manual_path,
                        func=func,
                        theorem=theorem,
                        context=repair_context,
                    )
                if outcome.status == "completed":
                    self._rewrite_admitted_with_proof(
                        manual_path, theorem, outcome.tactics
                    )

            matching = [o for o in result.outcomes if o.theorem == theorem]
            if matching:
                idx = result.outcomes.index(matching[0])
                if outcome is not None:
                    result.outcomes[idx] = outcome
                else:
                    matching[0].status = "failed"
                    matching[0].error = error

            final = self.pipeline.compile_coq_file(str(manual_path))
            result.file_compiles = final.success
            if final.success:
                result.error = ""
                self._emit("file.compile_ok", {"file": str(manual_path)})
                return True
            error = (
                "Manual file failed to compile after final repair:\n"
                + (final.stderr[:2000] or "(no stderr)")
            )
            result.error = error
            if outcome is not None and outcome.status == "completed":
                outcome.status = "failed"
                outcome.error = error
        if handled:
            self._emit("file.compile_failed", {"error": result.error})
        return handled

    # ==================================================================
    # CHiP — Contract-checked Hierarchical Proving
    # ==================================================================

    def _chip_enabled(self) -> bool:
        return bool(self._chip.get("enabled")) and self.decomposer is not None

    def _prove_theorem(
        self,
        *,
        client: RocqMCPClient,
        manual_path: Path,
        func: str,
        theorem: str,
        context: dict,
    ) -> TheoremOutcome:
        """Dispatch a theorem to the CHiP decomposer or the linear loop.

        When CHiP is disabled the behaviour is identical to the legacy
        ``_prove_single_theorem`` path. When enabled, a lightweight triage
        decides whether the theorem is simple enough to prove directly (linear
        loop) or should be decomposed into a verified skeleton of holes.
        """
        if not self._chip_enabled():
            return self._prove_single_theorem(
                client=client,
                manual_path=manual_path,
                func=func,
                theorem=theorem,
                context=context,
            )

        statement = _extract_lemma_statement(
            manual_path.read_text(encoding="utf-8"), theorem
        )
        # A single rocq_start gives us the real initial goal for triage and,
        # on the decompose path, the state to verify the skeleton against.
        try:
            initial = client.rocq_start(file=str(manual_path), theorem=theorem)
        except RocqMCPError as e:
            log.debug("chip rocq_start failed (%s); falling back to direct", e)
            return self._prove_single_theorem(
                client=client, manual_path=manual_path, func=func,
                theorem=theorem, context=context,
            )
        if initial.state_id is None:
            return self._prove_single_theorem(
                client=client, manual_path=manual_path, func=func,
                theorem=theorem, context=context,
            )

        initial_goal_text = initial.format_goals(max_goals=3)
        ctx_blocks = self._chip_context_blocks(context, theorem)

        # Resume: a previously decomposed idea whose skeleton is still valid
        # skips triage and goes straight back into the goal tree.
        existing = self.store.load(func, theorem)
        resume = bool(
            existing and existing.mode == "chip" and existing.skeleton and existing.holes
        )

        mode = "decompose"
        reason = "resume existing skeleton" if resume else ""
        if resume:
            pass
        elif self._chip.get("force_decompose", False):
            mode, reason = "decompose", "force_decompose enabled"
        else:
            try:
                decision = self.decomposer.triage(
                    theorem=theorem,
                    statement=statement,
                    initial_goal=initial_goal_text,
                    func=func,
                    context_blocks=ctx_blocks,
                )
                mode, reason = decision.mode, decision.reason
            except Exception:
                log.debug("chip triage failed; defaulting to direct", exc_info=True)
                mode, reason = "direct", "triage error"
        self._emit(
            "chip.triage",
            {"theorem": theorem, "mode": mode, "reason": reason[:200]},
        )

        if mode == "direct":
            return self._prove_single_theorem(
                client=client, manual_path=manual_path, func=func,
                theorem=theorem, context=context,
                pre_notes=(
                    "chip triage: direct — "
                    + (reason.strip() or "无理由（模型未给出/启发式判定）"),
                ),
            )

        return self._prove_theorem_chip(
            client=client,
            manual_path=manual_path,
            func=func,
            theorem=theorem,
            statement=statement,
            initial=initial,
            initial_goal_text=initial_goal_text,
            context_blocks=ctx_blocks,
            existing=existing if resume else None,
            context=context,
        )

    def _chip_context_blocks(self, context: dict, theorem: str) -> dict[str, str]:
        return {
            "goal 中的相关 definitions": context.get(
                "definitions_by_theorem", {}
            ).get(theorem, ""),
            "lib 可用引理索引 (节选)": (context.get("lib_index", "") or "")[:4000],
        }

    def _preprocess_probe(
        self, *, client: RocqMCPClient, manual_path: Path, theorem: str
    ) -> tuple[str, str]:
        """Run the project's standard preprocessing once and return its state.

        Returns ``(tactic, goal_text)`` where ``tactic`` is the preprocessing
        command that succeeded (``pre_process.`` for code VCs,
        ``pre_process_default.`` for strategy VCs) and ``goal_text`` is the
        resulting proof state. Feeding this real post-preprocess state to the
        decomposer is what lets it (a) use hypothesis / variable names that
        actually exist instead of re-introducing already-bound ones (the
        ``src_pre is already used`` failure) and (b) write hole propositions
        that typecheck. Returns ``("", "")`` if preprocessing cannot run.
        """
        try:
            is_strategy = self.project.is_strategy_proof(manual_path)
        except Exception:
            is_strategy = False
        primary = "pre_process_default." if is_strategy else "pre_process."
        candidates = [primary] + [
            t for t in ("pre_process.", "pre_process_default.") if t != primary
        ]
        for tac in candidates:
            try:
                base = client.rocq_start(file=str(manual_path), theorem=theorem)
            except RocqMCPError:
                return "", ""
            if base.state_id is None:
                return "", ""
            try:
                st = client.rocq_check(tac, from_state=base.state_id)
            except RocqMCPError:
                continue
            if _proof_state_has_error(st):
                continue
            return tac, st.format_goals(max_goals=2, max_chars=6000)
        return "", ""

    @staticmethod
    def _taken_hyp_names(goal_text: str) -> list[str]:
        """Extract hypothesis / variable names bound in a proof state.

        Used to warn the decomposer which names are already taken so its hole
        asserts (``assert (Hk : ...)``) don't collide (the ``H1 is already
        used`` failure). Best-effort line scan of the hypotheses shown before
        each ``|-`` separator.
        """
        names: list[str] = []
        for line in (goal_text or "").splitlines():
            head = line.split("|-", 1)[0]
            m = re.match(r"\s*([A-Za-z_][\w']*(?:\s*,\s*[A-Za-z_][\w']*)*)\s*:", head)
            if not m:
                continue
            for tok in m.group(1).split(","):
                tok = tok.strip()
                if tok and tok not in names:
                    names.append(tok)
        return names

    def _print_probe_for_empty_search(
        self, *, client: RocqMCPClient, manual_path: Path, query: str
    ) -> str:
        """Auto-``Print`` the constant behind an empty bare-constant Search.

        Coq's ``Search c`` only lists lemmas whose *statement* mentions ``c``.
        When ``c`` is a thin wrapper definition (e.g.
        ``store_undef_char_array_rec``, which unfolds to
        ``store_undef_array_rec``), every library lemma is stated on the
        underlying constant, so the Search legitimately comes back empty even
        though ``Print c`` works and lemmas about the unfolded head constant
        exist. Feeding the definition body back lets the agent redirect its
        Search to that head constant instead of concluding "no lemmas exist"
        and sinking into a low-level manual proof.

        Returns a pre-formatted ``$ Print ...`` block to append to the query
        outputs, or ``""`` when the query is not a bare-constant Search / the
        Print itself yields nothing.
        """
        ident = _bare_search_identifier(query)
        if not ident:
            return ""
        cmd = f"Print {ident}."
        try:
            res = client.rocq_query(
                cmd,
                file=str(manual_path),
                workspace=str(self.project.verify_root),
                max_results=None,
            )
        except Exception:
            log.debug("empty-search Print probe failed", exc_info=True)
            return ""
        payload = res.data or res.text
        if isinstance(payload, dict):
            body = str(payload.get("output") or "")
        else:
            body = str(payload or "")
        if not res.success or _query_output_is_empty(body):
            return ""
        return (
            f"$ {cmd}\n"
            "（自动补充）`Search " + ident + "` 没有结果不代表没有可用引理——"
            "Search 只匹配**陈述里直接出现该常量**的引理；该常量是一个包装定义，"
            "其定义体如下：\n"
            + _clip(body, limit=8000)
            + "\n提示：请改为 Search 上面定义体中真正的底层头常量"
            "（unfold 后出现的谓词），库中的引理通常以它为陈述对象。"
        )

    def _prove_theorem_chip(
        self,
        *,
        client: RocqMCPClient,
        manual_path: Path,
        func: str,
        theorem: str,
        statement: str,
        initial: ProofState,
        initial_goal_text: str,
        context_blocks: dict[str, str],
        existing: ProofIdea | None,
        context: dict | None = None,
    ) -> TheoremOutcome:
        self._emit("chip.start", {"func": func, "theorem": theorem})
        deadline = self._theorem_deadline()

        idea = existing or ProofIdea(theorem=theorem, func=func)
        idea.theorem = theorem
        idea.func = func
        idea.file = str(manual_path)
        idea.goal = initial_goal_text or idea.goal or statement
        idea.mode = "chip"
        idea.status = "in_progress"
        idea.attempts += 1

        # --- Pillar 1: obtain an interface-verified skeleton ---
        parsed = None
        if existing and existing.skeleton:
            reparsed = parse_skeleton(existing.skeleton)
            ok, err = self._verify_skeleton(
                client=client, manual_path=manual_path, theorem=theorem,
                skeleton=existing.skeleton,
            )
            if reparsed.ok and ok:
                parsed = reparsed
                idea.log_note("chip: reusing verified skeleton from prior run")

        if parsed is None:
            # Enrich the decomposer's context with the *real* post-preprocess
            # state + the hypothesis names already bound there, so it writes
            # collision-free hole asserts against a concrete state instead of
            # guessing the prefix blind.
            skeleton_ctx = dict(context_blocks)
            pp_tactic, pp_state = self._preprocess_probe(
                client=client, manual_path=manual_path, theorem=theorem
            )
            if pp_state:
                skeleton_ctx[f"预处理后真实证明状态（起手用 `{pp_tactic}`）"] = pp_state
                taken = self._taken_hyp_names(pp_state)
                if taken:
                    skeleton_ctx[
                        "已占用的假设/变量名（洞名严禁与之相同，请用 Hchip1/Hchip2…）"
                    ] = ", ".join(taken)
            parsed = self._obtain_verified_skeleton(
                client=client, manual_path=manual_path, func=func,
                theorem=theorem, statement=statement,
                initial_goal_text=initial_goal_text,
                context_blocks=skeleton_ctx, idea=idea,
            )
        if parsed is None or not parsed.ok:
            idea.status = "failed"
            self.store.save(idea)
            self._emit("chip.skeleton_failed", {"theorem": theorem})
            # Fall back to the linear loop: decomposition failed, but the
            # theorem may still be provable directly.
            idea.log_note("chip: skeleton unavailable; falling back to direct loop")
            self.store.save(idea)
            return self._prove_single_theorem(
                client=client, manual_path=manual_path, func=func,
                theorem=theorem, context=context or {"short_by_full": {}},
                pre_notes=(
                    "chip triage: decompose, 但骨架生成/验证失败, 回退线性循环",
                ),
            )

        idea.skeleton = parsed.raw
        idea.combinator = parsed.combinator
        # Merge freshly parsed holes with any cached proofs from a prior run.
        idea.holes = self._merge_holes(parsed.holes, existing.holes if existing else [])
        self.store.save(idea)
        self._emit(
            "chip.skeleton_verified",
            {"theorem": theorem, "holes": len(idea.holes)},
        )

        # --- Pillar 2 + 3: solve each hole; persist progress immediately ---
        # The skeleton machine-checked every hole's interface, so the holes
        # are independent obligations: solve them in parallel when configured
        # (each worker thread gets its own rocq-mcp session).
        max_depth = int(self._chip.get("max_depth", 1))
        pending = [h for h in idea.holes if not (h.completed and h.proof_tactics)]
        workers = 1
        if self._chip.get("parallel_holes", False) and len(pending) > 1:
            workers = min(
                max(1, int(self._chip.get("hole_workers", 4))), len(pending)
            )
        if workers > 1:
            all_done = self._solve_holes_parallel(
                manual_path=manual_path, func=func, theorem=theorem,
                idea=idea, holes=pending, context_blocks=context_blocks,
                deadline=deadline, max_depth=max_depth, workers=workers,
            )
        else:
            all_done = True
            for hole in pending:
                if deadline is not None and time.monotonic() > deadline:
                    all_done = False
                    idea.log_note("chip: theorem timeout while solving holes")
                    break
                solved = self._solve_hole(
                    client=client, manual_path=manual_path, func=func,
                    theorem=theorem, hole=hole, idea=idea,
                    context_blocks=context_blocks, deadline=deadline,
                    max_depth=max_depth,
                )
                with self._idea_lock:
                    self.store.save(idea)  # anytime persistence per hole
                if solved:
                    self._emit(
                        "chip.hole_done",
                        {"theorem": theorem, "hole": hole.name}
                    )
                else:
                    all_done = False
                    self._emit(
                        "chip.hole_failed",
                        {"theorem": theorem, "hole": hole.name}
                    )
                    if self._chip.get("stop_on_first_hole_failure", False):
                        break

        done, total = idea.hole_progress()
        if not all_done or done < total:
            idea.status = "failed"
            self.store.save(idea)
            self._emit(
                "chip.salvage",
                {
                    "theorem": theorem,
                    "holes_done": done,
                    "holes_total": total,
                    "salvage_rate": round(done / total, 3) if total else 0.0,
                },
            )
            return self._finalize_chip(
                idea=idea,
                outcome=TheoremOutcome(
                    theorem=theorem, status="failed",
                    error=(
                        f"CHiP: {done}/{total} subgoals discharged; theorem "
                        "incomplete (partial progress persisted)"
                    ),
                    idea_path=str(self.store.path_for(func, theorem)),
                ),
                manual_path=manual_path, statement=statement,
            )

        # --- Assemble + verify the complete proof (correct by construction) ---
        hole_proofs = {h.name: h.proof_tactics for h in idea.holes}
        assembled = assemble_skeleton_proof(idea.skeleton, hole_proofs)
        # Strict mode: the assembled proof must be Qed-able — a lingering
        # `admit` inside any hole's proof is a failure here, unlike the
        # interface-verification passes above where admitted holes are the
        # expected state.
        ok, err = self._verify_skeleton(
            client=client, manual_path=manual_path, theorem=theorem,
            skeleton=assembled, allow_admitted=False,
        )
        if not ok:
            idea.status = "failed"
            idea.log_note(f"chip: assembled proof failed final verification: {err[:300]}")
            self.store.save(idea)
            self._emit("chip.assembly_failed", {"theorem": theorem, "error": err[:300]})
            return self._finalize_chip(
                idea=idea,
                outcome=TheoremOutcome(
                    theorem=theorem, status="failed",
                    error=f"CHiP assembly verification failed: {err[:600]}",
                    idea_path=str(self.store.path_for(func, theorem)),
                ),
                manual_path=manual_path, statement=statement,
            )

        tactics = _sanitize_completed_tactics(
            [ln for ln in assembled.splitlines() if ln.strip()]
        )
        idea.final_proof = "\n".join(tactics).strip()
        idea.status = "completed"
        self.store.save(idea)
        self._emit(
            "chip.done",
            {"theorem": theorem, "holes": total, "tactics": len(tactics)},
        )
        return self._finalize_chip(
            idea=idea,
            outcome=TheoremOutcome(
                theorem=theorem, status="completed", tactics=tactics,
                idea_path=str(self.store.path_for(func, theorem)),
            ),
            manual_path=manual_path, statement=statement,
        )

    def _finalize_chip(
        self,
        *,
        idea: ProofIdea,
        outcome: TheoremOutcome,
        manual_path: Path,
        statement: str,
    ) -> TheoremOutcome:
        """Memory bookkeeping for a finished CHiP theorem (best-effort)."""
        if self.memory is not None:
            try:
                with self._memory_lock:
                    current_ids = [
                        r.item.id for r in self.memory.current_results()
                    ]
                    if outcome.status == "completed":
                        self.memory.record_success(current_ids)
                    else:
                        self.memory.record_failure(current_ids)
            except Exception:
                log.debug("chip memory bookkeeping failed", exc_info=True)
        return outcome

    def _obtain_verified_skeleton(
        self,
        *,
        client: RocqMCPClient,
        manual_path: Path,
        func: str,
        theorem: str,
        statement: str,
        initial_goal_text: str,
        context_blocks: dict[str, str],
        idea: ProofIdea,
    ):
        """Propose → parse → verify a skeleton, retrying with feedback.

        Returns a parsed skeleton (``ParsedSkeleton``) on success or ``None``.
        """
        attempts = int(self._chip.get("max_skeleton_attempts", 3))
        feedback = ""
        for i in range(max(1, attempts)):
            try:
                skeleton, summary = self.decomposer.propose_skeleton(
                    theorem=theorem, statement=statement,
                    initial_goal=initial_goal_text,
                    func=func, context_blocks=context_blocks, feedback=feedback,
                )
            except Exception as e:
                log.debug("propose_skeleton failed: %s", e, exc_info=True)
                feedback = f"skeleton proposal raised: {e}"
                continue
            if not skeleton:
                feedback = "no skeleton produced; output a single ```json block with a `skeleton` string"
                continue
            parsed = parse_skeleton(skeleton)
            if not parsed.ok:
                feedback = f"skeleton parse error: {parsed.error}"
                idea.log_note(f"chip: skeleton parse rejected (attempt {i+1}): {parsed.error}")
                continue
            ok, err = self._verify_skeleton(
                client=client, manual_path=manual_path, theorem=theorem,
                skeleton=parsed.raw,
            )
            if ok:
                if summary:
                    idea.summary = summary
                idea.log_note(
                    f"chip: skeleton verified (attempt {i+1}, {len(parsed.holes)} holes)"
                )
                return parsed
            feedback = (
                "the skeleton (with every hole `by admit`) did NOT close all "
                f"goals / raised an error:\n{err}"
            )
            idea.log_note(f"chip: skeleton verification failed (attempt {i+1}): {err[:200]}")
        return None

    @staticmethod
    def _merge_holes(
        fresh: list[ProofHole], cached: list[ProofHole]
    ) -> list[ProofHole]:
        """Carry over proofs of cached holes onto freshly parsed holes.

        Matches by ``(name, proposition)`` so a re-verified identical skeleton
        resumes its completed subgoals instead of re-proving them.
        """
        by_key = {(h.name, h.proposition): h for h in cached}
        out: list[ProofHole] = []
        for h in fresh:
            prev = by_key.get((h.name, h.proposition))
            if prev and prev.completed and prev.proof_tactics:
                h.status = "completed"
                h.proof_tactics = list(prev.proof_tactics)
                h.subholes = list(prev.subholes)
            out.append(h)
        return out

    def _verify_skeleton(
        self,
        *,
        client: RocqMCPClient,
        manual_path: Path,
        theorem: str,
        skeleton: str,
        setup: str = "",
        allow_admitted: bool = True,
    ) -> tuple[bool, str]:
        """Run ``skeleton`` from the theorem's start state; check it closes.

        ``setup`` is an optional tactic script replayed before the skeleton
        (used to verify a nested sub-skeleton inside a focused hole context);
        in that case the skeleton only needs to close the hole's goal (goal 1
        after the ``assert``), not the outer goals kept open by the setup.

        ``allow_admitted`` controls how a "no visible goals but not Qed-able"
        state is treated. A skeleton whose holes are ``by admit.`` can NEVER
        reach ``proof_finished=True``: every ``admit`` turns into a *given up*
        goal and Coq only accepts ``Admitted.``, not ``Qed.``. That state is
        exactly what interface verification must accept (goals all closed,
        only given-up holes remain). For the final assembled proof pass
        ``allow_admitted=False`` so a hidden ``admit`` inside a hole's proof is
        rejected.

        Returns ``(ok, error)``.
        """
        try:
            base = client.rocq_start(file=str(manual_path), theorem=theorem)
        except RocqMCPError as e:
            return False, f"rocq_start failed: {e}"
        if base.state_id is None:
            return False, "rocq_start returned no state_id"
        state = base
        target_goals = 0
        if setup.strip():
            try:
                state = client.rocq_check(setup, from_state=state.state_id)
            except RocqMCPError as e:
                return False, f"setup replay failed: {e}"
            if _proof_state_has_error(state):
                return False, "setup replay error: " + _clip(
                    state.raw.get("error") or state.format_goals(), 600
                )
            # The setup ends with `assert (H : P).`, adding P as goal 1 on top
            # of the outer goals. The nested skeleton is verified once it
            # discharges that goal, i.e. drops back below the post-setup count.
            target_goals = max(0, state.goal_count - 1)
        try:
            st = client.rocq_check(skeleton, from_state=state.state_id)
        except RocqMCPError as e:
            return False, f"rocq_check failed: {e}"
        if _proof_state_has_error(st):
            return False, _clip(st.raw.get("error") or st.format_goals(), 800)
        if _proof_state_effectively_finished(st):
            return True, ""
        raw = st.raw or {}
        shelved = int(raw.get("shelved_goals") or 0)
        given_up = int(raw.get("given_up_goals") or 0)
        if st.goal_count <= target_goals:
            if allow_admitted and shelved == 0:
                return True, ""
            detail = []
            if given_up:
                detail.append(f"{given_up} given-up (admitted) goal(s)")
            if shelved:
                detail.append(f"{shelved} shelved goal(s)")
            what = ", ".join(detail) or "an unfinished proof state"
            if not allow_admitted:
                return False, (
                    "all visible goals are closed but the proof is not "
                    f"Qed-able: {what} remain — a hole's proof still contains "
                    "`admit`."
                )
            return False, (
                "all visible goals are closed but the state has "
                f"{what} — shelved goals (unresolved evars) are not allowed "
                "in a skeleton."
            )
        return False, "did not close all goals; remaining:\n" + st.format_goals(
            max_goals=3
        )

    def _new_hole_client(self):
        """Launch (or fabricate, in tests) a dedicated rocq-mcp client.

        Each parallel hole worker needs its own client subprocess: the
        JSON-RPC stdio transport and the pet session state are not designed
        for interleaved use from multiple threads.
        """
        if self._hole_client_factory is not None:
            return self._hole_client_factory()
        workspace = (
            str(self.project.verify_root) if self.project is not None else None
        )
        return RocqMCPClient.launch(self._rocq_config, workspace=workspace)

    def _solve_holes_parallel(
        self,
        *,
        manual_path: Path,
        func: str,
        theorem: str,
        idea: ProofIdea,
        holes: list[ProofHole],
        context_blocks: dict[str, str],
        deadline: float | None,
        max_depth: int,
        workers: int,
    ) -> bool:
        """Solve independent skeleton holes concurrently.

        Worker threads pull holes off a shared queue; each thread lazily
        launches one dedicated rocq-mcp client that it reuses for every hole
        it picks up, and runs the exact same full proving system used on the
        sequential path (``_solve_hole`` → full idea/prove/judge loop, with
        recursive re-decomposition). The parent idea is persisted under
        ``_idea_lock`` after every hole so anytime-persistence survives
        concurrency. Returns True only when *every* pending hole was solved.
        """
        todo: queue.Queue[ProofHole] = queue.Queue()
        for h in holes:
            todo.put(h)
        stop_early = bool(self._chip.get("stop_on_first_hole_failure", False))
        stop = threading.Event()
        results: dict[str, bool] = {}
        results_lock = threading.Lock()

        self._emit(
            "chip.holes_parallel",
            {"theorem": theorem, "holes": len(holes), "workers": workers},
        )

        def _worker() -> None:
            client_cm = None
            hole_client = None
            try:
                while not stop.is_set():
                    try:
                        hole = todo.get_nowait()
                    except queue.Empty:
                        return
                    if deadline is not None and time.monotonic() > deadline:
                        with results_lock:
                            results[hole.name] = False
                        idea.log_note(
                            f"chip: theorem timeout before hole {hole.name}"
                        )
                        continue
                    if hole_client is None:
                        client_cm = self._new_hole_client()
                        hole_client = client_cm.__enter__()
                    solved = False
                    try:
                        solved = self._solve_hole(
                            client=hole_client, manual_path=manual_path,
                            func=func, theorem=theorem, hole=hole, idea=idea,
                            context_blocks=context_blocks, deadline=deadline,
                            max_depth=max_depth,
                        )
                    except Exception:
                        log.exception(
                            "parallel hole solving crashed for %s", hole.name
                        )
                        hole.status = "failed"
                    with self._idea_lock:
                        self.store.save(idea)  # anytime persistence per hole
                    with results_lock:
                        results[hole.name] = solved
                    self._emit(
                        "chip.hole_done" if solved else "chip.hole_failed",
                        {"theorem": theorem, "hole": hole.name, "parallel": True},
                    )
                    if not solved and stop_early:
                        stop.set()
            except Exception:
                log.exception("chip hole worker crashed")
            finally:
                if client_cm is not None:
                    try:
                        client_cm.__exit__(None, None, None)
                    except Exception:
                        log.debug("hole client shutdown failed", exc_info=True)

        threads = [
            threading.Thread(target=_worker, name=f"chip-hole-{i}", daemon=True)
            for i in range(workers)
        ]
        for t in threads:
            t.start()
        for t in threads:
            t.join()
        return len(results) == len(holes) and all(results.values())

    def _solve_hole(
        self,
        *,
        client: RocqMCPClient,
        manual_path: Path,
        func: str,
        theorem: str,
        hole: ProofHole,
        idea: ProofIdea,
        context_blocks: dict[str, str],
        deadline: float | None,
        max_depth: int,
    ) -> bool:
        """Prove one hole; recursively re-decompose it on failure.

        Realises Pillar 2 (subgoal-level solving with recursive
        re-decomposition and per-hole budget) — each hole is an independent
        obligation whose exact proposition was machine-checked by the
        skeleton, so a failure here never corrupts sibling holes.

        By default (``chip.full_prover_holes``) the hole is discharged by the
        *full* proving system — the same idea-agent plan → prove-agent tactic
        → judge → replan/rollback loop (with skills, memory, attempt cache and
        search dedup) used for whole theorems — run in subgoal mode against
        the hole's machine-checked proposition. ``full_prover_holes: false``
        falls back to the legacy lightweight focused loop.

        Full-recursive variant (``chip.triage_holes``, default on): every
        subtheorem first re-enters the *same* mode selection as its parent —
        an LLM triage call decides per subtheorem whether it is proved
        directly or decomposed into a nested machine-checked skeleton. A
        subtheorem routed to decomposition whose nested skeleton fails falls
        back to direct proving, mirroring the top-level fallback.
        """
        hole.attempts += 1
        full_prover = bool(self._chip.get("full_prover_holes", True))

        hole_mode = "direct"
        if (
            full_prover
            and bool(self._chip.get("triage_holes", True))
            and hole.depth < max_depth
        ):
            reason = ""
            try:
                decision = self.decomposer.triage(
                    theorem=f"{theorem}::{hole.name}",
                    statement=hole.proposition,
                    initial_goal=hole.proposition,
                    func=func,
                    context_blocks=context_blocks,
                )
                if decision.mode in ("direct", "decompose"):
                    hole_mode = decision.mode
                reason = decision.reason
            except Exception:
                log.debug(
                    "chip hole triage failed; defaulting to direct", exc_info=True
                )
                hole_mode, reason = "direct", "triage error"
            self._emit(
                "chip.hole_triage",
                {
                    "theorem": theorem,
                    "hole": hole.name,
                    "mode": hole_mode,
                    "reason": (reason or "")[:200],
                },
            )

        if hole_mode == "decompose":
            # Hierarchical-first recursion: treat the subtheorem exactly like
            # its parent goal and split it into a nested verified skeleton.
            if self._decompose_hole(
                client=client, manual_path=manual_path, func=func,
                theorem=theorem, hole=hole, idea=idea,
                context_blocks=context_blocks,
                deadline=deadline, max_depth=max_depth,
            ):
                verified, why = self._verify_hole_proof(
                    client=client, manual_path=manual_path, theorem=theorem,
                    hole=hole, tactics=hole.proof_tactics,
                )
                if verified:
                    return True
                idea.log_note(
                    f"chip: triaged-decomposed hole {hole.name} rejected at "
                    f"braced re-check: {why[:300]}"
                )
                self._emit(
                    "chip.hole_rejected",
                    {"theorem": theorem, "hole": hole.name, "error": why[:300]},
                )
            # Nested skeleton failed — fall back to direct proving below.
            hole.status = "pending"

        if full_prover:
            ok, tactics = self._prove_hole_full(
                client=client, manual_path=manual_path, func=func,
                theorem=theorem, hole=hole, context_blocks=context_blocks,
                deadline=deadline,
            )
            note = "solved by full prover system (idea+prove+judge)"
        else:
            ok, tactics = self._prove_hole_focused(
                client=client, manual_path=manual_path, func=func,
                theorem=theorem, hole=hole, idea=idea,
                context_blocks=context_blocks, deadline=deadline,
            )
            note = "solved by focused loop"
        if ok:
            # Gate acceptance on the proof working in its final assembled
            # (braced) shape, so a hole marked completed can no longer be
            # the cause of a chip.assembly_failed at the very end.
            verified, why = self._verify_hole_proof(
                client=client, manual_path=manual_path, theorem=theorem,
                hole=hole, tactics=tactics,
            )
            if verified:
                hole.status = "completed"
                hole.proof_tactics = tactics
                hole.notes = note
                self._persist_hole_lemma(hole, func=func, theorem=theorem)
                return True
            ok = False
            idea.log_note(
                f"chip: hole {hole.name} solved but rejected at braced "
                f"re-check: {why[:300]}"
            )
            self._emit(
                "chip.hole_rejected",
                {"theorem": theorem, "hole": hole.name, "error": why[:300]},
            )

        if hole.depth >= max_depth or hole_mode == "decompose":
            # Depth exhausted, or decomposition was already tried on the
            # triage-routed path above — no second decomposition attempt.
            hole.status = "failed"
            return False

        # Recursive re-decomposition: treat the hole proposition as a fresh
        # goal *inside its replayed context* and split it further.
        solved = self._decompose_hole(
            client=client, manual_path=manual_path, func=func, theorem=theorem,
            hole=hole, idea=idea, context_blocks=context_blocks,
            deadline=deadline, max_depth=max_depth,
        )
        if not solved:
            return False
        # The re-decomposed proof (nested skeleton + child proofs) must also
        # survive the braced assembled shape.
        verified, why = self._verify_hole_proof(
            client=client, manual_path=manual_path, theorem=theorem,
            hole=hole, tactics=hole.proof_tactics,
        )
        if not verified:
            hole.status = "failed"
            idea.log_note(
                f"chip: re-decomposed hole {hole.name} rejected at braced "
                f"re-check: {why[:300]}"
            )
            self._emit(
                "chip.hole_rejected",
                {"theorem": theorem, "hole": hole.name, "error": why[:300]},
            )
            return False
        return True

    def _prove_hole_full(
        self,
        *,
        client: RocqMCPClient,
        manual_path: Path,
        func: str,
        theorem: str,
        hole: ProofHole,
        context_blocks: dict[str, str],
        deadline: float | None,
    ) -> tuple[bool, list[str]]:
        """Discharge one hole with the full proving system in subgoal mode.

        Runs ``_prove_single_theorem`` against ``theorem`` with a
        :class:`_SubgoalSpec` that replays the hole's prefix, opens the hole
        as goal 1 and treats "goal count back at the pre-assert level" as
        completion. The sub-proof gets its own persisted idea file
        (``<theorem>::<hole>``), the full judge/replan/rollback machinery,
        skills and memory, and the attempt-cache / search-history dedup that
        the legacy focused loop lacked. Returns ``(ok, proof_tactics)``.
        """
        spec = _SubgoalSpec(
            name=hole.name,
            proposition=hole.proposition,
            prefix=hole.prefix,
            context_blocks=dict(context_blocks),
            max_steps=int(self._chip.get("hole_max_steps", 60)),
            max_retry=int(self._chip.get("hole_max_retries", 8)),
            max_revise=int(self._chip.get("hole_max_revisions", 3)),
            deadline=deadline,
        )
        try:
            outcome = self._prove_single_theorem(
                client=client, manual_path=manual_path, func=func,
                theorem=theorem, context={"short_by_full": {}}, subgoal=spec,
            )
        except Exception:
            log.exception("full-system hole proving crashed for %s", hole.name)
            return False, []
        if outcome.status == "completed" and outcome.tactics:
            return True, list(outcome.tactics)
        return False, []

    def _open_hole_setup(self, hole: ProofHole) -> str:
        """Tactic script that reaches the point where ``hole`` is goal 1.

        Replays the hole's prefix (earlier holes stay ``by admit``) and opens
        the hole with ``assert (name : prop).`` so the proposition becomes the
        first, focused goal.
        """
        parts = []
        if hole.prefix.strip():
            parts.append(hole.prefix.strip())
        parts.append(f"assert ({hole.name} : {hole.proposition}).")
        return "\n".join(parts)

    def _verify_hole_proof(
        self,
        *,
        client: RocqMCPClient,
        manual_path: Path,
        theorem: str,
        hole: ProofHole,
        tactics: list[str],
    ) -> tuple[bool, str]:
        """Re-check a solved hole's proof in its final *assembled* shape.

        The hole was solved in a session where its goal sat unbraced after a
        bare ``assert``; :func:`assemble_skeleton_proof` will splice it back
        as ``assert (H : P).\\n{ <proof> }``, where the braces demand that the
        script closes exactly that one goal, with no leaked ``admit`` (a
        given-up goal) and no unresolved evars (shelved goals). Verifying
        that exact shape here — prefix replayed, earlier holes still ``by
        admit`` — means a hole that passes cannot be the reason the final
        assembly verification fails. Returns ``(ok, reason)``.
        """
        clean = [str(t) for t in tactics if str(t).strip()]
        if not clean:
            return False, "hole proof is empty"
        if _tactics_contain_admit(clean):
            return False, "hole proof contains admit/give_up"
        try:
            base = client.rocq_start(file=str(manual_path), theorem=theorem)
        except RocqMCPError as e:
            return False, f"rocq_start failed: {e}"
        if base.state_id is None:
            return False, "rocq_start returned no state_id"
        state = base
        if hole.prefix.strip():
            try:
                state = client.rocq_check(
                    hole.prefix.strip(), from_state=state.state_id
                )
            except RocqMCPError as e:
                return False, f"prefix replay failed: {e}"
            if _proof_state_has_error(state):
                return False, "prefix replay error: " + _clip(
                    state.raw.get("error") or state.format_goals(), 400
                )
        base_raw = state.raw or {}
        base_goals = state.goal_count
        base_shelved = int(base_raw.get("shelved_goals") or 0)
        base_given_up = int(base_raw.get("given_up_goals") or 0)
        script = (
            f"assert ({hole.name} : {hole.proposition}).\n"
            "{\n" + "\n".join(clean) + "\n}"
        )
        try:
            st = client.rocq_check(script, from_state=state.state_id)
        except RocqMCPError as e:
            return False, f"braced replay failed: {e}"
        if _proof_state_has_error(st):
            return False, "braced replay error: " + _clip(
                st.raw.get("error") or st.format_goals(), 400
            )
        if st.proof_finished:
            # Qed-able already — by definition no given-up/shelved goals.
            return True, ""
        raw = st.raw or {}
        if st.goal_count != base_goals:
            return False, (
                f"braced proof left {st.goal_count} goal(s), expected "
                f"{base_goals} — the script touched or closed sibling goals"
            )
        if int(raw.get("given_up_goals") or 0) > base_given_up:
            return False, "braced proof left a given-up goal (hidden admit)"
        if int(raw.get("shelved_goals") or 0) > base_shelved:
            return False, "braced proof left shelved goals (unresolved evars)"
        return True, ""

    def _prove_hole_focused(
        self,
        *,
        client: RocqMCPClient,
        manual_path: Path,
        func: str,
        theorem: str,
        hole: ProofHole,
        idea: ProofIdea,
        context_blocks: dict[str, str],
        deadline: float | None,
    ) -> tuple[bool, list[str]]:
        """Drive idea+prove agents to discharge a single hole's proposition.

        Starts a fresh rocq session, replays the hole prefix, opens the hole
        as goal 1, then runs a compact plan/step/judge loop restricted to that
        goal. The hole is done when the goal count returns to its pre-``assert``
        value (goal 1 discharged). Returns ``(ok, proof_tactics)``.
        """
        try:
            base = client.rocq_start(file=str(manual_path), theorem=theorem)
        except RocqMCPError as e:
            log.debug("hole rocq_start failed: %s", e)
            return False, []
        if base.state_id is None:
            return False, []

        state = base
        if hole.prefix.strip():
            try:
                state = client.rocq_check(hole.prefix.strip(), from_state=state.state_id)
            except RocqMCPError as e:
                log.debug("hole prefix replay failed: %s", e)
                return False, []
            if _proof_state_has_error(state):
                return False, []
        goals_before = state.goal_count

        try:
            state = client.rocq_check(
                f"assert ({hole.name} : {hole.proposition}).",
                from_state=state.state_id,
            )
        except RocqMCPError as e:
            log.debug("hole assert-open failed: %s", e)
            return False, []
        if _proof_state_has_error(state):
            return False, []
        target = goals_before  # hole discharged when we return to this count

        # Mini idea for planning/judging this focused subgoal. The plan is a
        # best-effort seed for prove-agent; a single rolling step is kept so the
        # agent always has a concrete target even if planning is skipped/fails.
        sub_idea = ProofIdea(
            theorem=f"{theorem}::{hole.name}",
            func=func,
            goal=hole.proposition,
        )
        if self._chip.get("plan_holes", True):
            try:
                self.idea_agent.generate_plan(
                    theorem=sub_idea.theorem,
                    statement=hole.proposition,
                    initial_goal=state.format_goals(max_goals=1),
                    func=func,
                    context_blocks=context_blocks,
                )
            except Exception:
                log.debug("hole plan generation failed", exc_info=True)
        step = ProofStep(
            index=1,
            description=f"证明子目标 {hole.name}: {hole.proposition}",
            expected_tactic="",
            expected_state_change="关闭该子目标（回到断言前的 goal 数）",
        )
        sub_idea.steps = [step]

        max_steps = int(self._chip.get("hole_max_steps", 40))
        max_retry = int(self._chip.get("hole_max_retries", 6))
        collected: list[str] = []
        recent: list[str] = []
        failures: list[dict[str, str]] = []
        retry = 0

        for _ in range(max_steps):
            if deadline is not None and time.monotonic() > deadline:
                return False, []
            mem_q = self._build_memory_query(
                agent=ProveAgent.AGENT_NAME, theorem=sub_idea.theorem, func=func,
                statement=hole.proposition,
                goal_text=state.format_goals(max_goals=1),
                step=step,
                recent_tactics=tuple(recent[-6:]),
            )
            mem_ctx = self._memory_attachment(ProveAgent.AGENT_NAME, query=mem_q)
            try:
                suggestion = self.prove_agent.next_tactic(
                    idea=sub_idea, step=step,
                    state_text=state.format_goals(max_goals=1),
                    previous_failures=failures[-4:],
                    retry_count=retry,
                    recent_tactics=tuple(recent[-6:]),
                    memory_context=mem_ctx,
                )
            except Exception:
                log.debug("hole next_tactic failed", exc_info=True)
                return False, collected
            if suggestion.needs_plan_revision or suggestion.is_empty:
                # No tactic to try; give up on the focused loop (recursion may
                # still rescue the hole).
                return False, collected
            tactic = suggestion.tactic.strip()
            if not tactic:
                return False, collected
            try:
                new_state = client.rocq_check(tactic, from_state=state.state_id)
            except RocqMCPError as e:
                failures.append({"tactic": tactic, "error": str(e)})
                retry += 1
                if retry > max_retry:
                    return False, collected
                continue
            if _proof_state_has_error(new_state):
                err = new_state.raw.get("error") or new_state.format_goals()
                failures.append({"tactic": tactic, "error": _clip(err, 600)})
                retry += 1
                if retry > max_retry:
                    return False, collected
                continue
            # Progress made.
            collected.append(tactic)
            recent.append(tactic)
            failures = []
            retry = 0
            state = new_state
            if state.proof_finished or state.goal_count <= target:
                return True, _sanitize_completed_tactics(collected)
        return False, collected

    def _decompose_hole(
        self,
        *,
        client: RocqMCPClient,
        manual_path: Path,
        func: str,
        theorem: str,
        hole: ProofHole,
        idea: ProofIdea,
        context_blocks: dict[str, str],
        deadline: float | None,
        max_depth: int,
    ) -> bool:
        """Split a failed hole into a nested verified sub-skeleton and solve it."""
        setup = self._open_hole_setup(hole)
        # Baseline: how many goals remain after opening the hole (goal 1 = P).
        attempts = int(self._chip.get("max_skeleton_attempts", 3))
        feedback = ""
        sub_parsed = None
        for i in range(max(1, attempts)):
            if deadline is not None and time.monotonic() > deadline:
                break
            try:
                skeleton, _summary = self.decomposer.propose_skeleton(
                    theorem=f"{theorem}::{hole.name}",
                    statement=hole.proposition,
                    initial_goal=hole.proposition,
                    func=func, context_blocks=context_blocks, feedback=feedback,
                )
            except Exception:
                feedback = "proposal error; retry"
                continue
            if not skeleton:
                feedback = "no skeleton produced"
                continue
            parsed = parse_skeleton(skeleton)
            if not parsed.ok:
                feedback = f"parse error: {parsed.error}"
                continue
            # Verify the nested skeleton closes P (goal 1) inside its context.
            ok, err = self._verify_skeleton(
                client=client, manual_path=manual_path, theorem=theorem,
                skeleton=parsed.raw, setup=setup,
            )
            if ok:
                sub_parsed = parsed
                break
            feedback = f"nested skeleton did not close the subgoal:\n{err}"
        if sub_parsed is None:
            hole.status = "failed"
            return False

        # Build child holes whose prefix reproduces context *inside* P's proof.
        child_prefix_base = setup
        children: list[ProofHole] = []
        for ch in sub_parsed.holes:
            child = ProofHole(
                name=ch.name,
                proposition=ch.proposition,
                prefix=(child_prefix_base + ("\n" + ch.prefix if ch.prefix.strip() else "")),
                depth=hole.depth + 1,
            )
            children.append(child)
        hole.subholes = children
        idea.log_note(
            f"chip: re-decomposed hole {hole.name} into {len(children)} subholes"
        )
        with self._idea_lock:
            self.store.save(idea)

        all_ok = True
        for ch in children:
            if deadline is not None and time.monotonic() > deadline:
                all_ok = False
                break
            solved = self._solve_hole(
                client=client, manual_path=manual_path, func=func, theorem=theorem,
                hole=ch, idea=idea, context_blocks=context_blocks,
                deadline=deadline, max_depth=max_depth,
            )
            with self._idea_lock:
                self.store.save(idea)
            if not solved:
                all_ok = False
                if self._chip.get("stop_on_first_hole_failure", False):
                    break
        if not all_ok:
            hole.status = "failed"
            return False

        # The hole's proof is the nested skeleton with its subholes filled.
        sub_proofs = {c.name: c.proof_tactics for c in children}
        hole.proof_tactics = _sanitize_completed_tactics(
            [ln for ln in assemble_skeleton_proof(sub_parsed.raw, sub_proofs).splitlines()
             if ln.strip()]
        )
        hole.status = "completed"
        hole.notes = f"solved by re-decomposition into {len(children)} subholes"
        self._persist_hole_lemma(hole, func=func, theorem=theorem)
        return True

    def _persist_hole_lemma(
        self, hole: ProofHole, *, func: str, theorem: str
    ) -> None:
        """Materialise a proven hole as a reusable lemma_knowledge memory.

        Realises the cross-run half of Pillar 3: a discharged subgoal becomes
        durable, retrievable knowledge so future proofs (and re-runs) can reuse
        it. Best-effort — never blocks the proof loop.
        """
        if self.memory is None or not self._chip.get("persist_holes", True):
            return
        if not hole.proof_tactics:
            return
        try:
            body = (
                "## 命题\n```coq\n" + hole.proposition.strip() + "\n```\n\n"
                "## 已验证证明片段\n```coq\n"
                + "\n".join(hole.proof_tactics).strip()
                + "\n```\n\n## 来源\nCHiP hole "
                + f"{hole.name} of {theorem}"
            )
            with self._memory_lock:
                self.memory.store.create_memory(
                    typ="lemma_knowledge",
                    slug=f"chip_{func}_{theorem}_{hole.name}",
                    title=f"CHiP subgoal {hole.name} ({theorem})",
                    description=_clip(hole.proposition, 240),
                    body=body,
                    metadata={"source_vcs": [theorem], "tags": ["chip", "subgoal"]},
                )
            self._emit("chip.hole_persisted", {"theorem": theorem, "hole": hole.name})
        except Exception:
            log.debug("persist hole lemma failed", exc_info=True)

    def _theorem_deadline(self) -> float | None:
        t = float(self._eval.get("theorem_timeout", 0) or 0)
        return time.monotonic() + t if t > 0 else None

    def _open_subgoal(
        self,
        *,
        client: RocqMCPClient,
        base: ProofState,
        spec: _SubgoalSpec,
    ) -> tuple[ProofState | None, int, str]:
        """Replay a hole's prefix and open its proposition as goal 1.

        Returns ``(state, target_goals, error)`` where ``target_goals`` is the
        goal count recorded *before* the ``assert`` — the subgoal is complete
        once the visible count drops back to that level. ``state`` is ``None``
        on failure with a diagnostic in ``error``.
        """
        state = base
        if spec.prefix.strip():
            try:
                state = client.rocq_check(
                    spec.prefix.strip(), from_state=state.state_id
                )
            except RocqMCPError as e:
                return None, 0, f"subgoal prefix replay failed: {e}"
            if _proof_state_has_error(state):
                return None, 0, "subgoal prefix replay error: " + _clip(
                    state.raw.get("error") or state.format_goals(), 600
                )
        target = state.goal_count
        try:
            state = client.rocq_check(
                f"assert ({spec.name} : {spec.proposition}).",
                from_state=state.state_id,
            )
        except RocqMCPError as e:
            return None, 0, f"subgoal assert-open failed: {e}"
        if _proof_state_has_error(state):
            return None, 0, "subgoal assert-open error: " + _clip(
                state.raw.get("error") or state.format_goals(), 600
            )
        return state, target, ""

    # ------------------------------------------------------------------
    # Per-theorem loop
    # ------------------------------------------------------------------

    def _prove_single_theorem(
        self,
        *,
        client: RocqMCPClient,
        manual_path: Path,
        func: str,
        theorem: str,
        context: dict,
        subgoal: _SubgoalSpec | None = None,
        pre_notes: tuple[str, ...] = (),
    ) -> TheoremOutcome:
        """Prove one theorem — or, in *subgoal mode*, one CHiP hole.

        ``pre_notes`` are routing breadcrumbs (e.g. the CHiP triage verdict)
        logged into the idea file so a "direct mode" run remains auditable.

        When ``subgoal`` is given, the same full proving system (idea-agent
        plan → prove-agent tactic → judge → replan/rollback, with skills,
        memory, attempt cache and search-history dedup) is aimed at a single
        skeleton hole: the session replays the hole's prefix, opens the hole
        with ``assert (name : prop).`` and treats "goal count back at the
        pre-assert level" as completion. The sub-proof is persisted as its
        own idea file under the label ``<theorem>::<hole>``.
        """
        # ``base_theorem`` addresses the rocq session (the real Lemma name);
        # ``theorem`` becomes the sub-proof label used for the idea store,
        # events and memory queries in subgoal mode.
        base_theorem = theorem
        if subgoal is not None:
            theorem = f"{base_theorem}::{subgoal.name}"
        self._emit("theorem.start", {"func": func, "theorem": theorem})

        # --- 1. idea-agent: plan ---
        if subgoal is not None:
            statement = subgoal.proposition
            idea_context = {
                "定理所属函数": func,
                "当前子目标（CHiP 洞）": f"{subgoal.name} : {subgoal.proposition}",
                "已验证骨架前缀（已在会话中重放，不要重复执行）": (
                    subgoal.prefix.strip() or "(无前缀)"
                ),
                **subgoal.context_blocks,
            }
        else:
            statement = _extract_lemma_statement(
                manual_path.read_text(encoding="utf-8"), theorem
            )
            idea_context = {
                "定理所属函数": func,
                "当前 manual proof skeleton": _extract_existing_proof_prefix(
                    manual_path.read_text(encoding="utf-8"), theorem
                ),
                "goal 中的相关 definitions": context.get(
                    "definitions_by_theorem", {}
                ).get(theorem, ""),
                "lib 可用引理索引 (节选)": context.get("lib_index", "")[:4000],
            }
        existing = self.store.load(func, theorem)

        # Start rocq-mcp session first so we can include the real initial goal.
        try:
            initial = client.rocq_start(
                file=str(manual_path), theorem=base_theorem
            )
        except RocqMCPError as e:
            return TheoremOutcome(
                theorem=theorem, status="failed", error=f"rocq_start failed: {e}"
            )
        if initial.state_id is None:
            return TheoremOutcome(
                theorem=theorem,
                status="failed",
                error=(
                    "rocq_start returned no state_id: "
                    + (initial.raw.get("error") or initial.format_goals())
                ),
            )

        # Subgoal mode: replay the hole prefix and open the hole as goal 1.
        # ``subgoal_target`` is the goal count to return to for completion.
        # The shelved/given-up baselines record the counts right after the
        # open (the prefix's `by admit` holes legitimately contribute
        # given-up goals); completion must not add to either, otherwise the
        # hole was "closed" by admit or left unresolved evars and the final
        # assembled proof could never be Qed-ed.
        subgoal_target = 0
        subgoal_base_shelved = 0
        subgoal_base_given_up = 0
        if subgoal is not None:
            initial, subgoal_target, open_err = self._open_subgoal(
                client=client, base=initial, spec=subgoal
            )
            if initial is None:
                return TheoremOutcome(
                    theorem=theorem, status="failed", error=open_err
                )
            _base_raw = initial.raw or {}
            subgoal_base_shelved = int(_base_raw.get("shelved_goals") or 0)
            subgoal_base_given_up = int(_base_raw.get("given_up_goals") or 0)

        initial_goal_text = initial.format_goals(max_goals=3)
        session = _SkillSession()

        def _finalize(outcome: TheoremOutcome) -> TheoremOutcome:
            """Attach telemetry and update/extract memory before returning."""
            outcome.skills_activated = sorted(session.activated_ever)
            outcome.rollbacks = rollback_count
            outcome.rollback_from_step = last_rollback["from"]
            outcome.rollback_to_step = last_rollback["to"]
            outcome.prove_escalations = prove_escalation_count
            if self.memory is not None:
                with self._memory_lock:
                    current_ids = [
                        r.item.id for r in self.memory.current_results()
                    ]
                    if outcome.status == "completed":
                        self.memory.record_success(current_ids)
                    elif outcome.status == "failed":
                        self.memory.record_failure(current_ids)
                try:
                    with self._memory_lock:
                        candidate_paths = self.memory.extract_after_theorem(
                            idea=idea,
                            outcome_status=outcome.status,
                            statement=statement,
                            manual_path=manual_path,
                        )
                    if candidate_paths:
                        idea.log_note(
                            f"memory candidates extracted: {len(candidate_paths)}"
                        )
                        self.store.save(idea)
                        self._emit(
                            "memory.extracted",
                            {
                                "theorem": theorem,
                                "count": len(candidate_paths),
                            },
                        )
                except Exception:
                    log.debug("memory finalize hook failed", exc_info=True)
            return outcome

        initial_memory_query = self._build_memory_query(
            agent=IdeaAgent.PLAN_AGENT,
            theorem=theorem,
            func=func,
            statement=statement,
            goal_text=initial_goal_text,
        )
        self._start_memory_prefetch(initial_memory_query)
        plan_memory_context = self._memory_attachment(
            IdeaAgent.PLAN_AGENT, query=initial_memory_query
        )

        idea = self.idea_agent.generate_plan(
            theorem=theorem,
            statement=statement,
            initial_goal=initial_goal_text,
            func=func,
            context_blocks=idea_context,
            existing_idea=existing,
            already_loaded=set(session.activated_ever),
            force_load=session.consume_force_load(IdeaAgent.PLAN_AGENT),
            extra_resources=session.consume_resources(IdeaAgent.PLAN_AGENT),
            memory_context=plan_memory_context,
        )
        new_skills = self._absorb_skill_telemetry(
            session,
            agent=IdeaAgent.PLAN_AGENT,
            theorem=theorem,
            activated=self.idea_agent.last_activated_skills,
            skipped=self.idea_agent.last_skipped_skills,
            load_skills=self.idea_agent.last_load_skill_requests,
            load_resources=self.idea_agent.last_load_resource_requests,
            tokens=self.idea_agent.last_prompt_tokens,
            notes=self.idea_agent.last_assembly_notes,
        )
        if new_skills:
            idea.log_note(
                f"skills activated ({IdeaAgent.PLAN_AGENT}): {', '.join(new_skills)}"
            )
        for note in pre_notes:
            idea.log_note(note)
        idea.file = str(manual_path)
        idea_path = self.store.save(idea)

        def _effectively_finished(proof_state: ProofState) -> bool:
            if subgoal is not None:
                # Hole completion = the assert-opened goal is discharged, i.e.
                # the visible goal count drops back to (or below) the level
                # recorded before the ``assert``. ``proof_finished`` cannot be
                # reached here because earlier admitted holes keep the outer
                # proof un-Qed-able. Any *new* given-up goal (admit) or
                # shelved goal (unresolved evar) relative to the post-open
                # baseline means the hole was not really proved.
                if _proof_state_has_error(proof_state):
                    return False
                raw = proof_state.raw or {}
                if int(raw.get("given_up_goals") or 0) > subgoal_base_given_up:
                    return False
                if int(raw.get("shelved_goals") or 0) > subgoal_base_shelved:
                    return False
                return (
                    proof_state.proof_finished
                    or proof_state.goal_count <= subgoal_target
                )
            return _proof_state_effectively_finished(proof_state)

        def _ambiguous_no_goals(proof_state: ProofState) -> bool:
            if subgoal is not None:
                # Goal-count completion above already covers every no-goal
                # shape; treating them as ambiguous would deadlock the hole.
                return False
            return _proof_state_ambiguous_no_goals(proof_state)

        def _complete_success(
            *,
            proof_state: ProofState,
            step: ProofStep | None,
            tactic: str = "",
            reason: str,
        ) -> TheoremOutcome:
            if step is not None and step.status != "completed":
                step.mark_completed(tactic)
            idea.log_note(reason)
            if subgoal is not None:
                # rocq's own proof_tactics include the prefix replay and the
                # assert-open; the hole proof is exactly the accepted step
                # tactics of this sub-plan.
                tactics = self._collect_tactics(idea)
            else:
                tactics = proof_state.proof_tactics or self._collect_tactics(idea)
            if tactic.strip() and not _tactic_lines_are_suffix(tactics, tactic):
                tactics.append(tactic.strip())
            tactics = _sanitize_completed_tactics(tactics)
            if subgoal is not None:
                # Informational queries (Search/Check/Print/...) never change
                # the proof state; drop them so the hole's proof script stays
                # minimal when spliced back into the skeleton.
                tactics = [t for t in tactics if not _is_query_tactic(t)]
            idea.final_proof = "\n".join(tactics).strip()
            idea.status = "completed"
            self.store.save(idea)
            self._emit("theorem.done", {"theorem": theorem, "tactics": len(tactics)})
            return _finalize(TheoremOutcome(
                theorem=theorem,
                status="completed",
                iterations=iterations,
                tactics=tactics,
                idea_path=str(idea_path),
            ))

        self._emit(
            "theorem.plan",
            {
                "theorem": theorem,
                "steps": len(idea.steps),
                "idea_path": str(idea_path),
            },
        )

        # --- 2. step-by-step loop ---
        state = initial
        iterations = 0
        max_steps = int(self._eval.get("max_steps_per_theorem", 60))
        max_retry = int(self._eval.get("max_tactic_retries", 4))
        max_revise = int(self._eval.get("max_idea_revisions", 3))
        rollback_stuck_threshold = int(
            self._eval.get("rollback_stuck_threshold", 4)
        )
        max_rollbacks = int(self._eval.get("max_rollbacks", 3))
        # Per-theorem wall-clock budget (seconds). 0/negative disables it.
        # Enforced between proof steps (top of the outer and inner loops): once
        # the cumulative time spent on this theorem exceeds the limit, we abort
        # and report the theorem as failed. A single in-flight rocq/LLM call is
        # still bounded by their own timeouts, so the effective bound is
        # ``theorem_timeout + at most one step's call timeout``.
        theorem_timeout = float(self._eval.get("theorem_timeout", 0) or 0)
        theorem_deadline = (
            time.monotonic() + theorem_timeout if theorem_timeout > 0 else None
        )
        if subgoal is not None:
            # Subgoal mode: CHiP hole budgets replace the theorem budgets, and
            # the whole goal tree shares the chip theorem's deadline.
            max_steps = subgoal.max_steps
            max_retry = subgoal.max_retry
            max_revise = subgoal.max_revise
            theorem_deadline = subgoal.deadline

        def _timed_out() -> bool:
            return theorem_deadline is not None and time.monotonic() > theorem_deadline

        def _timeout_outcome() -> TheoremOutcome:
            idea.log_note(
                f"theorem timeout: exceeded {theorem_timeout:.0f}s wall-clock "
                "budget; marking theorem as failed"
            )
            self.store.save(idea)
            self._emit(
                "theorem.timeout",
                {"theorem": theorem, "timeout": theorem_timeout},
            )
            return _finalize(TheoremOutcome(
                theorem=theorem,
                status="failed",
                iterations=iterations,
                error=(
                    f"theorem proving exceeded the configured time limit of "
                    f"{theorem_timeout:.0f}s (eval.theorem_timeout)"
                ),
                idea_path=str(idea_path),
            ))

        recent_tactics: list[str] = []
        step_idx = 0
        # Theorem-level search memory that *survives* replans (the per-step
        # ``_AttemptCache`` is reset on every new step, so it cannot catch a
        # planner that keeps re-issuing semantically equivalent searches across
        # replans). Maps a normalised query string to whether its last result
        # was empty, plus a counter of consecutive empty searches so we can
        # force a strategy switch once the search route is exhausted.
        search_history: dict[str, bool] = {}
        empty_search_log: list[str] = []
        consecutive_empty_searches = 0
        # Stable, theorem-scoped knowledge gathered from *successful* Rocq
        # queries (Search/Print/Check/About/Locate). Unlike ``prev_failures``
        # (which is intentionally reset on every new step / replan), this buffer
        # is NEVER cleared mid-theorem, so a query result keeps informing the
        # *immediately following* tactic attempts even across replans. It is
        # injected into every prove-agent call and every idea-agent replan.
        # Ordered, deduped by normalised query (latest wins), length-capped.
        query_knowledge: list[dict[str, str]] = []

        def _record_query_knowledge(query: str, result: str) -> None:
            text = (result or "").strip()
            if not text or _query_output_is_empty(text):
                return
            key = _normalise_query_string(query)
            query_knowledge[:] = [
                e for e in query_knowledge
                if _normalise_query_string(e["query"]) != key
            ]
            query_knowledge.append(
                {"query": query.strip(), "result": _clip(text, limit=8000)}
            )
            # Keep only the most recent few so the prompt stays bounded.
            if len(query_knowledge) > _MAX_QUERY_KNOWLEDGE:
                del query_knowledge[: len(query_knowledge) - _MAX_QUERY_KNOWLEDGE]
            # Mirror into the shared replan context so *every* idea-agent
            # _extend_plan call (there are many) sees the accumulated query
            # knowledge without threading a new argument through each call site.
            block = _query_knowledge_block()
            if block:
                idea_context["已确认的查询结果（稳定上下文，跨重规划保留）"] = block

        def _query_knowledge_block() -> str:
            """Render the stable query knowledge as a replan context block."""
            if not query_knowledge:
                return ""
            lines = []
            for e in query_knowledge:
                lines.append(f"$ {e['query']}\n{e['result']}")
            return "\n\n".join(lines)
        # Per-step pre-execution proof-state snapshots, keyed by step.index.
        # Populated lazily the first time we encounter each step. Used by
        # _try_step_rollback to rewind to before an earlier structural
        # commitment (assert / pose proof / ...) when the current step has
        # exhausted its idea-revision budget.
        step_state_history: dict[int, ProofState] = {}
        # Number of rollbacks performed so far on this theorem. Rollback used to
        # be one-shot; it is now allowed up to ``max_rollbacks`` times so a
        # replan that walks into another dead end after a rollback can still be
        # rewound. Bounded to guarantee termination.
        rollback_count = 0
        # Cross-step "stuck" tracking (does NOT reset per step). ``idea_revisions``
        # is intentionally per-step, so on its own it can never accumulate enough
        # to trigger a rollback when each step only revises once or twice before
        # the plan moves on. These counters survive step changes / replans so a
        # proof that keeps replanning without advancing the rocq-mcp state is
        # eventually rewound. ``last_progress_state_id`` starts as None so the
        # very first round does not count as "no progress".
        rounds_without_progress = 0
        last_progress_state_id: int | None = None
        unprovable_signals = 0
        # Latest rollback range (from_step → to_step) attached to the outcome
        # so the run-level summary can tell whether rollback rescued the proof.
        last_rollback: dict[str, int] = {"from": 0, "to": 0}
        # Counter for prove-agent NEEDS_PLAN_REVISION escalations across this
        # theorem; surfaced via ``TheoremOutcome.prove_escalations``.
        prove_escalation_count = 0

        def _try_rollback_and_replan(
            current_step: ProofStep,
            origin_reason: str,
        ) -> tuple[ProofState, ProofIdea] | None:
            """Rollback + replan from before a collapsing/structural predecessor.

            Allowed up to ``max_rollbacks`` times per theorem. Returns
            ``(new_state, new_idea)`` on success — caller should assign them
            back, reset budgets, and ``break`` out of the inner loop. Returns
            ``None`` when no rollback is available (budget exhausted, or no
            eligible predecessor), and the caller should proceed with its
            normal failure handling.
            """
            nonlocal rollback_count
            rewound, predecessor = self._try_step_rollback(
                idea=idea,
                current_step=current_step,
                step_state_history=step_state_history,
                rollback_allowed=rollback_count < max_rollbacks,
                current_state=state,
            )
            if rewound is None or predecessor is None:
                return None
            self._apply_rollback(
                idea=idea,
                predecessor=predecessor,
                current_step=current_step,
                step_state_history=step_state_history,
            )
            rollback_count += 1
            last_rollback["from"] = current_step.index
            last_rollback["to"] = predecessor.index
            idea.log_note(
                f"step {current_step.index}: {origin_reason}; "
                f"rolling back to before step {predecessor.index} "
                f"(tactic `{(predecessor.actual_tactic or '').strip()[:120]}`) "
                f"[rollback {rollback_count}/{max_rollbacks}]"
            )
            self._emit(
                "step.rollback",
                {
                    "theorem": theorem,
                    "from_step": current_step.index,
                    "to_step": predecessor.index,
                    "reason": origin_reason,
                    "structural_tactic": (predecessor.actual_tactic or "")[:200],
                    "rollback_count": rollback_count,
                    "max_rollbacks": max_rollbacks,
                },
            )
            replan_reason = (
                f"自动回退（第 {rollback_count}/{max_rollbacks} 次）：步骤 {current_step.index} 经历 "
                f"{origin_reason}，仍未能继续。判断更早的步骤 "
                f"{predecessor.index} 引入了不可在当前步骤内回退的结构性 "
                f"tactic `{(predecessor.actual_tactic or '').strip()[:200]}`，"
                f"很可能这是错误方向的根因。proof state 已经被恢复到步骤 "
                f"{predecessor.index} 执行前的形态；请从该状态重新规划，"
                f"避免再次使用相同方向的 assert / pose proof / enough / set 等"
                f"结构性承诺，并遵循规划 skill 中对应目标族的 mandatory "
                f"route（而不是重建同形态的子目标）。"
            )
            new_idea = self._extend_plan(
                idea,
                rewound,
                func,
                theorem,
                idea_context,
                session=session,
                replan_reason=replan_reason,
            )
            self.store.save(new_idea)
            return rewound, new_idea
        while iterations < max_steps:
            if _timed_out():
                return _timeout_outcome()
            if _effectively_finished(state):
                return _complete_success(
                    proof_state=state,
                    step=None,
                    reason="proof completed before requesting another tactic",
                )

            step = idea.current_step()
            if step is None:
                # Plan exhausted but proof not finished — ask idea-agent
                # for a follow-up step grounded in the current state.
                idea.log_note("plan exhausted; probing for extra step")
                idea = self._extend_plan(
                    idea, state, func, theorem, idea_context, session=session
                )
                self.store.save(idea)
                step = idea.current_step()
                if step is None:
                    break

            step_idx += 1
            # Record the pre-execution state for this step on first encounter,
            # so a later rollback can rewind here. Re-encountering the same
            # step (e.g. after a revise_idea that keeps it open) deliberately
            # does NOT overwrite the original snapshot.
            if step.index not in step_state_history:
                step_state_history[step.index] = state

            # Cross-step stuck detection (fix a): if the rocq-mcp state has not
            # advanced across several consecutive replan rounds, the proof is
            # grinding without progress — rewind to before the step that
            # collapsed the state instead of waiting for per-step budgets to
            # exhaust (they reset every step and so never accumulate).
            if state.state_id != last_progress_state_id:
                last_progress_state_id = state.state_id
                rounds_without_progress = 0
                unprovable_signals = 0
            else:
                rounds_without_progress += 1
            if (
                rollback_count < max_rollbacks
                and rollback_stuck_threshold > 0
                and rounds_without_progress >= rollback_stuck_threshold
            ):
                rollback = _try_rollback_and_replan(
                    current_step=step,
                    origin_reason=(
                        f"连续 {rounds_without_progress} 轮重规划证明状态无推进"
                    ),
                )
                if rollback is not None:
                    state, idea = rollback
                    rounds_without_progress = 0
                    last_progress_state_id = state.state_id
                    unprovable_signals = 0
                    continue

            self._emit(
                "step.start",
                {"theorem": theorem, "step": step.index, "desc": step.description},
            )

            tactic_retries = 0
            idea_revisions = 0
            prev_failures: list[dict[str, str]] = []
            hint = ""
            attempt_cache = _AttemptCache(step)

            # Inner loop: try to discharge this step (may retry or revise).
            while True:
                if _timed_out():
                    return _timeout_outcome()
                iterations += 1
                if iterations > max_steps:
                    idea.log_note(
                        f"giving up: exceeded max_steps_per_theorem ({max_steps})"
                    )
                    break

                planned_query = (step.search_query or "").strip()
                cached_planned_query = (
                    attempt_cache.get(kind="query", text=planned_query)
                    if planned_query
                    else None
                )
                if cached_planned_query and cached_planned_query.status == "ok":
                    # Resuming from an idea file that already contains a
                    # successful planned query should not call prove-agent
                    # again. Complete the search step and replan the suffix
                    # from the same proof state, seeding idea-agent with the
                    # cached query result.
                    step.mark_completed(planned_query)
                    idea.log_note(
                        f"step {step.index} completed from cached search_query result; "
                        "replanning subsequent steps"
                    )
                    self._emit(
                        "step.done_revised",
                        {"theorem": theorem, "step": step.index},
                    )
                    idea = self._extend_plan(
                        idea,
                        state,
                        func,
                        theorem,
                        idea_context,
                        session=session,
                        replan_reason=(
                            f"Step {step.index} was a planned lemma-search step and "
                            "its query has already succeeded. Do not repeat the query. "
                            "Use the following Rocq query result to plan the next proof "
                            "step(s):\n"
                            f"$ {planned_query}\n"
                            f"{_clip(cached_planned_query.result, limit=12000)}"
                        ),
                    )
                    self.store.save(idea)
                    break

                if planned_query and search_history.get(
                    _normalise_query_string(planned_query)
                ):
                    # This (or an equivalent) search already returned no output
                    # in an earlier step/replan. Re-running it cannot help and
                    # only feeds another "empty search → replan → empty search"
                    # cycle. Complete the step and force a replan that abandons
                    # the search route entirely.
                    consecutive_empty_searches += 1
                    step.mark_completed(planned_query)
                    idea.log_note(
                        f"step {step.index} re-planned an already-empty search "
                        f"`{planned_query}`; skipping re-run and forcing a "
                        "strategy switch away from searching"
                    )
                    self._emit(
                        "step.search_loop_break",
                        {
                            "theorem": theorem,
                            "step": step.index,
                            "query": planned_query,
                        },
                    )
                    idea = self._extend_plan(
                        idea,
                        state,
                        func,
                        theorem,
                        idea_context,
                        session=session,
                        replan_reason=_abandon_search_replan_reason(empty_search_log),
                    )
                    self.store.save(idea)
                    break

                if planned_query:
                    suggestion = TacticSuggestion(
                        tactic=planned_query,
                        commentary="orchestrator enforced planned search_query",
                        raw_response=(
                            "# planned search_query\n```coq\n"
                            + planned_query
                            + "\n```"
                        ),
                    )
                    self._emit(
                        "step.planned_query",
                        {
                            "theorem": theorem,
                            "step": step.index,
                            "query": planned_query,
                        },
                    )
                else:
                    prove_memory_query = self._build_memory_query(
                        agent=ProveAgent.AGENT_NAME,
                        theorem=theorem,
                        func=func,
                        statement=statement,
                        goal_text=state.format_goals(max_goals=3),
                        step=step,
                        last_error=prev_failures[-1].get("error", "") if prev_failures else "",
                        recent_tactics=tuple(recent_tactics[-5:]),
                    )
                    self._start_memory_prefetch(prove_memory_query)
                    prove_memory_context = self._memory_attachment(
                        ProveAgent.AGENT_NAME, query=prove_memory_query
                    )

                    suggestion = self.prove_agent.next_tactic(
                        idea=idea,
                        step=step,
                        state_text=state.format_goals(max_goals=3),
                        previous_failures=prev_failures,
                        hint=hint,
                        retry_count=tactic_retries,
                        revision_count=idea_revisions,
                        recent_tactics=tuple(recent_tactics[-5:]),
                        already_loaded=set(session.activated_ever),
                        force_load=session.consume_force_load(ProveAgent.AGENT_NAME),
                        extra_resources=session.consume_resources(ProveAgent.AGENT_NAME),
                        memory_context=prove_memory_context,
                        query_knowledge=list(query_knowledge),
                    )
                    new_skills = self._absorb_skill_telemetry(
                        session,
                        agent=ProveAgent.AGENT_NAME,
                        theorem=theorem,
                        activated=self.prove_agent.last_activated_skills,
                        skipped=self.prove_agent.last_skipped_skills,
                        load_skills=self.prove_agent.last_load_skill_requests,
                        load_resources=self.prove_agent.last_load_resource_requests,
                        tokens=self.prove_agent.last_prompt_tokens,
                        notes=self.prove_agent.last_assembly_notes,
                    )
                    if new_skills:
                        idea.log_note(
                            f"skills activated ({ProveAgent.AGENT_NAME}): "
                            f"{', '.join(new_skills)}"
                        )
                hint = ""  # consume

                if suggestion.needs_plan_revision:
                    # prove-agent (in retry mode) explicitly escalated this
                    # step to plan revision: it judged the failure unfixable
                    # at the tactic level. Treat this analogously to the
                    # ``revise_idea`` verdict branch, but skip the judge call
                    # and the rocq-mcp roundtrip — the diagnosis is already in
                    # ``revision_reason``.
                    revision_reason = (
                        suggestion.revision_reason.strip()
                        or "prove-agent escalated to plan revision without a reason"
                    )
                    prove_escalation_count += 1
                    step.add_attempt(
                        kind="needs_plan_revision",
                        status="prove_escalated",
                        raw_response=_clip(suggestion.raw_response),
                        state_before=_clip(state.format_goals(max_goals=3)),
                        error=_clip(revision_reason),
                        retry=tactic_retries,
                        revision=idea_revisions,
                    )
                    idea_revisions += 1
                    idea.log_note(
                        f"step {step.index}: prove-agent escalated to "
                        f"revise_idea ({idea_revisions}/{max_revise}): "
                        f"{revision_reason}"
                    )
                    self._emit(
                        "step.needs_plan_revision",
                        {
                            "theorem": theorem,
                            "step": step.index,
                            "reason": revision_reason,
                        },
                    )
                    self.store.save(idea)
                    if idea_revisions > max_revise:
                        rollback = _try_rollback_and_replan(
                            current_step=step,
                            origin_reason=(
                                "prove-agent 多次升级 plan revision 后仍超出 "
                                f"max_revise={max_revise} 预算"
                            ),
                        )
                        if rollback is not None:
                            state, idea = rollback
                            tactic_retries = 0
                            idea_revisions = 0
                            prev_failures = []
                            hint = ""
                            break
                        idea.log_note(
                            f"step {step.index} abandoned: prove-agent "
                            "plan-revision escalations exhausted budget"
                        )
                        self.store.save(idea)
                        return _finalize(TheoremOutcome(
                            theorem=theorem,
                            status="failed",
                            iterations=iterations,
                            error=(
                                "prove-agent plan-revision escalations "
                                "exhausted idea revision budget"
                            ),
                            idea_path=str(idea_path),
                        ))
                    idea = self._extend_plan(
                        idea,
                        state,
                        func,
                        theorem,
                        idea_context,
                        session=session,
                        replan_reason=(
                            f"Step {step.index} 被 prove-agent 主动升级为 plan "
                            f"revision。诊断: {revision_reason}. "
                            "Replan from the unchanged current rocq-mcp state. "
                            "Preserve only completed steps before this point; "
                            "replace the current and later steps with a "
                            "different direction (typically: avoid the lemma "
                            "or wrapper that prove-agent reported as missing "
                            "or wrongly-shaped, and switch to an in-H "
                            "destructuring / search-first approach when "
                            "appropriate)."
                        ),
                    )
                    self.store.save(idea)
                    # State unchanged; restart the outer step loop so it picks
                    # up the newly generated replacement step instead of the
                    # stale step object captured before replanning.
                    prev_failures = []
                    tactic_retries = 0
                    hint = ""
                    break

                if suggestion.is_done or suggestion.is_empty:
                    # prove-agent says nothing more is needed. Accept that only
                    # when rocq-mcp also reports a finished proof; otherwise it
                    # is a bad tactic suggestion and must not consume the plan.
                    if _effectively_finished(state):
                        step.add_attempt(
                            kind="done_signal" if suggestion.is_done else "empty_tactic",
                            status="accepted",
                            raw_response=_clip(suggestion.raw_response),
                            state_before=_clip(state.format_goals(max_goals=3)),
                            proof_finished=True,
                            retry=tactic_retries,
                            revision=idea_revisions,
                        )
                        return _complete_success(
                            proof_state=state,
                            step=step,
                            reason=(
                                f"step {step.index} completed; prove-agent "
                                "signalled DONE and no goals remain"
                            ),
                        )
                    empty_reason = (
                        "prove-agent emitted DONE but rocq-mcp still has an unfinished proof state"
                        if suggestion.is_done
                        else "prove-agent response did not contain a runnable tactic after parsing"
                    )
                    step.add_attempt(
                        kind="done_signal" if suggestion.is_done else "empty_tactic",
                        status="rejected_unfinished",
                        raw_response=_clip(suggestion.raw_response),
                        state_before=_clip(state.format_goals(max_goals=3)),
                        error=empty_reason,
                        retry=tactic_retries,
                        revision=idea_revisions,
                    )
                    self.store.save(idea)
                    prev_failures.append(
                        {
                            "tactic": "DONE" if suggestion.is_done else "(empty tactic)",
                            "error": (
                                (
                                    "DONE is only valid when there are no remaining goals. "
                                    "The current proof is not confirmed finished; emit a "
                                    "real tactic for this step."
                                )
                                if suggestion.is_done
                                else (
                                    "The previous response did not parse to a runnable "
                                    "tactic. Emit only a concrete Coq tactic block."
                                )
                            ),
                        }
                    )
                    tactic_retries += 1
                    hint = (
                        (
                            "Do not output DONE unless the proof state explicitly has no "
                            "remaining goals. Continue with a concrete tactic."
                        )
                        if suggestion.is_done
                        else "Your previous response did not parse as a runnable tactic. Put the tactic inside one ```coq block."
                    )
                    if tactic_retries > max_retry:
                        idea_revisions += 1
                        idea.log_note(
                            f"step {step.index}: repeated premature DONE signals, "
                            "escalating to idea revision"
                        )
                        self.store.save(idea)
                        tactic_retries = 0
                        prev_failures = []
                        if idea_revisions > max_revise:
                            return _finalize(TheoremOutcome(
                                theorem=theorem,
                                status="failed",
                                iterations=iterations,
                                error="premature DONE signals exhausted revision budget",
                                idea_path=str(idea_path),
                            ))
                        idea = self._extend_plan(
                            idea,
                            state,
                            func,
                            theorem,
                            idea_context,
                            session=session,
                            replan_reason=(
                                f"Step {step.index} repeatedly produced DONE, but "
                                "rocq-mcp did not confirm proof completion. Replace "
                                "the current and later steps with actionable tactics."
                            ),
                        )
                        self.store.save(idea)
                        break
                    continue

                tactic = suggestion.tactic
                if tactic.strip():
                    recent_tactics.append(tactic.strip())
                self._emit(
                    "step.tactic",
                    {"theorem": theorem, "step": step.index, "tactic": tactic},
                )

                attempt_kind = "query" if _is_query_fragment(tactic) else "tactic"
                duplicate = attempt_cache.get(kind=attempt_kind, text=tactic)
                if duplicate is not None:
                    duplicate_msg = _duplicate_attempt_message(duplicate)
                    step.add_attempt(
                        kind=attempt_kind,
                        status="blocked_duplicate",
                        tactic=tactic if attempt_kind == "tactic" else "",
                        query=tactic if attempt_kind == "query" else "",
                        raw_response=_clip(suggestion.raw_response),
                        error=_clip(duplicate_msg),
                        retry=tactic_retries,
                        revision=idea_revisions,
                    )
                    self.store.save(idea)
                    prev_failures.append(
                        {
                            "tactic": tactic,
                            "error": duplicate_msg,
                            "kind": "query_result" if attempt_kind == "query" else "tactic",
                        }
                    )
                    tactic_retries += 1
                    hint = (
                        "Do not repeat an identical tactic/query in the same proof "
                        "state. Use the cached result/error below to try a different "
                        "tactic or ask for a different Search/Check."
                    )
                    if tactic_retries > max_retry:
                        idea.log_note(
                            f"step {step.index}: duplicate attempt cache exhausted "
                            "retry budget; asking idea-agent to revise"
                        )
                        tactic_retries = 0
                        prev_failures = []
                        idea_revisions += 1
                        if idea_revisions > max_revise:
                            return _finalize(TheoremOutcome(
                                theorem=theorem,
                                status="failed",
                                iterations=iterations,
                                error="duplicate attempts exhausted retry and revision budgets",
                                idea_path=str(idea_path),
                            ))
                        idea = self._extend_plan(
                            idea,
                            state,
                            func,
                            theorem,
                            idea_context,
                            session=session,
                            replan_reason=(
                                f"Step {step.index} repeated an identical "
                                f"{attempt_kind} that had already been tried. "
                                "Replace the current and later steps with a route "
                                "that avoids this loop."
                            ),
                        )
                        self.store.save(idea)
                        break
                    continue

                # In subgoal (CHiP hole) mode `admit`/`give_up` would satisfy
                # the goal-count completion check while making the assembled
                # theorem un-Qed-able, so block it before execution and steer
                # the prove-agent towards a real proof.
                if (
                    subgoal is not None
                    and attempt_kind == "tactic"
                    and _ADMIT_TOKEN_RE.search(tactic)
                ):
                    admit_msg = (
                        "`admit`/`give_up` is forbidden inside a CHiP hole "
                        "proof: the hole must be closed with a real proof, "
                        "otherwise the assembled theorem cannot be Qed-ed. "
                        "Prove the goal or try a different route."
                    )
                    step.add_attempt(
                        kind="tactic",
                        status="blocked_admit",
                        tactic=tactic,
                        raw_response=_clip(suggestion.raw_response),
                        error=admit_msg,
                        retry=tactic_retries,
                        revision=idea_revisions,
                    )
                    self.store.save(idea)
                    prev_failures.append({"tactic": tactic, "error": admit_msg})
                    tactic_retries += 1
                    hint = admit_msg
                    if tactic_retries > max_retry:
                        idea.log_note(
                            f"step {step.index}: repeated admit attempts in "
                            "hole proof exhausted retry budget; asking "
                            "idea-agent to revise"
                        )
                        tactic_retries = 0
                        prev_failures = []
                        idea_revisions += 1
                        if idea_revisions > max_revise:
                            return _finalize(TheoremOutcome(
                                theorem=theorem,
                                status="failed",
                                iterations=iterations,
                                error=(
                                    "hole proof kept emitting admit/give_up; "
                                    "retry and revision budgets exhausted"
                                ),
                                idea_path=str(idea_path),
                            ))
                        idea = self._extend_plan(
                            idea,
                            state,
                            func,
                            theorem,
                            idea_context,
                            session=session,
                            replan_reason=(
                                f"Step {step.index} repeatedly tried to close "
                                "the CHiP hole with admit/give_up, which is "
                                "forbidden. Replace the current and later "
                                "steps with a route that really proves the "
                                "hole's proposition."
                            ),
                        )
                        self.store.save(idea)
                        break
                    continue

                if attempt_kind == "query":
                    try:
                        query_preamble = _extract_query_preamble(
                            manual_path.read_text(encoding="utf-8")
                        )
                        query_outputs: list[str] = []
                        query_errors: list[str] = []
                        statuses: list[bool] = []
                        for query in _split_query_fragment(tactic):
                            query_result = client.rocq_query(
                                query,
                                file=str(manual_path),
                                workspace=str(self.project.verify_root),
                                max_results=None,
                            )
                            if not query_result.success and query_preamble:
                                fallback = client.rocq_query(
                                    query,
                                    preamble=query_preamble,
                                    workspace=str(self.project.verify_root),
                                    max_results=None,
                                )
                                if fallback.success:
                                    query_outputs.append(
                                        "$ "
                                        + query
                                        + "\n(file-mode query failed; "
                                        + "preamble fallback succeeded)"
                                    )
                                    query_result = fallback
                            payload = query_result.data or query_result.text
                            output = ""
                            if isinstance(payload, dict):
                                output = str(payload.get("output") or payload)
                            else:
                                output = str(payload)
                            local_output = ""
                            if not query_result.success:
                                local_output = _local_coq_query(
                                    query,
                                    project=self.project,
                                    current_file=manual_path,
                                )
                                if local_output:
                                    output = local_output
                            query_outputs.append(
                                f"$ {query}\n{_clip(output, limit=20000)}"
                            )
                            if query_result.error_message and not local_output:
                                query_errors.append(
                                    f"$ {query}\n{query_result.error_message}"
                                )
                            statuses.append(query_result.success or bool(local_output))
                            # Empty `Search <one constant>.` → the constant is
                            # often a wrapper definition whose lemmas are
                            # stated on its unfolded head constant. Auto-Print
                            # the definition so the agent redirects the Search
                            # instead of concluding "no lemmas exist".
                            if query_result.success and _query_output_is_empty(
                                output
                            ):
                                probe = self._print_probe_for_empty_search(
                                    client=client,
                                    manual_path=manual_path,
                                    query=query,
                                )
                                if probe:
                                    query_outputs.append(probe)
                        query_text = "\n\n".join(query_outputs)
                        query_error = "\n\n".join(query_errors)
                        if self.memory is not None and query_text:
                            try:
                                with self._memory_lock:
                                    paths = self.memory.extract_from_query_result(
                                        theorem=theorem,
                                        func=func,
                                        query=tactic,
                                        query_output=query_text,
                                        manual_path=manual_path,
                                    )
                                if paths:
                                    self._emit(
                                        "memory.extracted",
                                        {
                                            "theorem": theorem,
                                            "count": len(paths),
                                            "source": "query",
                                        },
                                    )
                            except Exception:
                                log.debug("query memory extraction failed", exc_info=True)
                        status = "ok" if statuses and all(statuses) else "error"
                        # Update theorem-level search memory (survives replans).
                        query_was_empty = _query_output_is_empty(query_text)
                        search_history[_normalise_query_string(tactic)] = query_was_empty
                        if query_was_empty:
                            consecutive_empty_searches += 1
                            if tactic not in empty_search_log:
                                empty_search_log.append(tactic)
                        else:
                            consecutive_empty_searches = 0
                            # Persist the result as stable context so it keeps
                            # informing the *next* tactic attempts even after a
                            # replan resets prev_failures.
                            _record_query_knowledge(tactic, query_text)
                        step.add_attempt(
                            kind="query",
                            status=status,
                            query=tactic,
                            raw_response=_clip(suggestion.raw_response),
                            result=query_text,
                            error=_clip(query_error, limit=8000),
                            retry=tactic_retries,
                            revision=idea_revisions,
                        )
                        attempt_cache.record(
                            kind="query",
                            text=tactic,
                            status=status,
                            result=query_text,
                            error=query_error,
                        )
                        self.store.save(idea)
                        self._emit(
                            "step.query",
                            {
                                "theorem": theorem,
                                "step": step.index,
                                "query": tactic,
                                "status": status,
                            },
                        )
                        prev_failures.append(
                            {
                                "tactic": tactic,
                                "query": tactic,
                                "error": (
                                    "Informational Rocq query result; use this output "
                                    "to choose the next proof tactic. Do not repeat "
                                    "queries that already failed; if a search was too "
                                    "specific, use one shorter keyword next:\n"
                                    + query_text
                                    + (("\n\nQuery errors:\n" + query_error) if query_error else "")
                                ),
                                "kind": "query_result",
                            }
                        )
                        if (
                            planned_query
                            and status == "ok"
                            and _normalise_query_string(planned_query)
                            == _normalise_query_string(tactic)
                        ):
                            step.mark_completed(tactic)
                            # Once several consecutive searches have all come
                            # back empty, stop asking the planner for yet
                            # another keyword variation and force a switch away
                            # from the search route. Otherwise just hand back
                            # the result so the planner can use it.
                            if (
                                query_was_empty
                                and consecutive_empty_searches
                                >= _MAX_CONSECUTIVE_EMPTY_SEARCHES
                            ):
                                idea.log_note(
                                    f"step {step.index} planned search returned no "
                                    f"output ({consecutive_empty_searches} consecutive "
                                    "empty searches); forcing a strategy switch away "
                                    "from searching"
                                )
                                replan_reason = _abandon_search_replan_reason(
                                    empty_search_log
                                )
                                self._emit(
                                    "step.search_loop_break",
                                    {
                                        "theorem": theorem,
                                        "step": step.index,
                                        "query": tactic,
                                    },
                                )
                            else:
                                idea.log_note(
                                    f"step {step.index} completed planned search_query; "
                                    "replanning subsequent steps from query result"
                                )
                                empty_note = (
                                    "\n\n注意：本次查询没有任何结果（no output）。"
                                    "你要找的 lemma 很可能不存在；不要再换关键词重复同族搜索，"
                                    "优先改用不依赖该 lemma 的证明路线（复用/改造已有假设、"
                                    "现有自动化或等价变换），或按规划 skill 规划新增辅助 lemma。"
                                    if query_was_empty
                                    else ""
                                )
                                replan_reason = (
                                    f"Step {step.index} executed the planned lemma-search "
                                    "query exactly. Proof state is unchanged; use this "
                                    "query result to replace the current and later steps. "
                                    "Do not keep another pending step that repeats the same "
                                    "search_query.\n"
                                    f"$ {tactic}\n"
                                    f"{_clip(query_text, limit=12000)}"
                                    + (
                                        ("\n\nQuery errors:\n" + _clip(query_error, limit=4000))
                                        if query_error
                                        else ""
                                    )
                                    + empty_note
                                )
                            idea = self._extend_plan(
                                idea,
                                state,
                                func,
                                theorem,
                                idea_context,
                                session=session,
                                replan_reason=replan_reason,
                            )
                            self.store.save(idea)
                            self._emit(
                                "step.done_revised",
                                {"theorem": theorem, "step": step.index},
                            )
                            break
                    except RocqMCPError as e:
                        step.add_attempt(
                            kind="query",
                            status="transport_error",
                            query=tactic,
                            raw_response=_clip(suggestion.raw_response),
                            error=_clip(str(e)),
                            retry=tactic_retries,
                            revision=idea_revisions,
                        )
                        attempt_cache.record(
                            kind="query",
                            text=tactic,
                            status="transport_error",
                            error=str(e),
                        )
                        prev_failures.append({"tactic": tactic, "error": str(e)})
                    tactic_retries += 1
                    hint = "Previous command was a Rocq query. Read its result and now emit a proof tactic, not another query, unless more lookup is essential."
                    if tactic_retries > max_retry:
                        idea.log_note(
                            f"step {step.index}: query/retry budget exhausted; asking idea-agent to revise"
                        )
                        tactic_retries = 0
                        prev_failures = []
                        idea_revisions += 1
                        if idea_revisions > max_revise:
                            return _finalize(TheoremOutcome(
                                theorem=theorem,
                                status="failed",
                                iterations=iterations,
                                error="query/retry and revision budgets exhausted",
                                idea_path=str(idea_path),
                            ))
                    continue

                # A real (non-query) proof tactic is about to run: the search
                # route is no longer the active blocker, so reset the
                # consecutive-empty-search counter.
                consecutive_empty_searches = 0
                try:
                    new_state = client.rocq_check(
                        tactic, from_state=state.state_id
                    )
                except RocqMCPError as e:
                    prev_failures.append({"tactic": tactic, "error": str(e)})
                    attempt_cache.record(
                        kind="tactic",
                        text=tactic,
                        status="transport_error",
                        error=str(e),
                    )
                    step.add_attempt(
                        kind="tactic",
                        status="transport_error",
                        tactic=tactic,
                        raw_response=_clip(suggestion.raw_response),
                        error=_clip(str(e)),
                        state_before=_clip(state.format_goals(max_goals=3)),
                        retry=tactic_retries,
                        revision=idea_revisions,
                    )
                    self.store.save(idea)
                    tactic_retries += 1
                    if tactic_retries > max_retry:
                        idea.log_note(
                            f"step {step.index} aborted after {tactic_retries} transport errors"
                        )
                        self.store.save(idea)
                        return _finalize(TheoremOutcome(
                            theorem=theorem,
                            status="failed",
                            iterations=iterations,
                            error=f"rocq-mcp transport error: {e}",
                            idea_path=str(idea_path),
                        ))
                    continue

                error = new_state.raw.get("error", "") or ""
                proof_done = _effectively_finished(new_state)
                if _ambiguous_no_goals(new_state):
                    ambiguous_error = error or (
                        "rocq-mcp returned no goals but proof_finished=False; "
                        "this can happen after an assertion subproof closes, "
                        "or when the session state expired before a valid new "
                        "proof state was produced"
                    )
                    step.add_attempt(
                        kind="tactic",
                        status="ambiguous_no_goals",
                        tactic=tactic,
                        raw_response=_clip(suggestion.raw_response),
                        error=_clip(ambiguous_error),
                        state_before=_clip(state.format_goals(max_goals=3)),
                        state_after=_clip(new_state.format_goals(max_goals=3)),
                        retry=tactic_retries,
                        revision=idea_revisions,
                    )
                    attempt_cache.record(
                        kind="tactic",
                        text=tactic,
                        status="ambiguous_no_goals",
                        error=ambiguous_error,
                    )
                    self.store.save(idea)
                    prev_failures.append(
                        {
                            "tactic": tactic,
                            "error": (
                                "The previous tactic produced an ambiguous no-goals "
                                "state with proof_finished=False. It may have only "
                                "closed an assertion/subproof, not the whole theorem. "
                                "Do not stop here; produce a tactic that continues "
                                "from the original goal or combines this assertion "
                                "with the remaining proof."
                            ),
                        }
                    )
                    tactic_retries += 1
                    hint = (
                        "rocq-mcp reported no goals but proof_finished=False after "
                        "the previous tactic. This is ambiguous and may only mean "
                        "an assert/subproof finished. Continue the theorem proof; "
                        "do not rely on no-goals unless proof_finished=True."
                    )
                    if tactic_retries > max_retry:
                        idea_revisions += 1
                        idea.log_note(
                            f"step {step.index}: ambiguous no-goals states exhausted "
                            "retry budget, asking idea-agent to replan"
                        )
                        self.store.save(idea)
                        tactic_retries = 0
                        prev_failures = []
                        if idea_revisions > max_revise:
                            return _finalize(TheoremOutcome(
                                theorem=theorem,
                                status="failed",
                                iterations=iterations,
                                error="ambiguous no-goals states exhausted revision budget",
                                idea_path=str(idea_path),
                            ))
                        idea = self._extend_plan(
                            idea,
                            state,
                            func,
                            theorem,
                            idea_context,
                            session=session,
                            replan_reason=(
                                f"Step {step.index} repeatedly produced no-goals "
                                "states with proof_finished=False. Replan from the "
                                "unchanged current state and avoid treating assertion "
                                "subproof completion as theorem completion."
                            ),
                        )
                        self.store.save(idea)
                        break
                    continue
                state_before_text = state.format_goals(max_goals=3)
                state_after_text = new_state.format_goals(max_goals=3)
                # Pre-judge: check whether prove-agent's tactic is consistent
                # with the planner's ``search_query`` field. The judge will
                # also evaluate this through the prompt, but emitting the
                # alignment event up here gives operators visibility before
                # the LLM call (and lets us short-circuit to revise_idea on
                # clearly violating cases without burning a judge round).
                search_alignment, search_alignment_detail = (
                    _search_query_alignment(
                        search_query=step.search_query,
                        tactic=tactic,
                    )
                )
                if search_alignment != "ok_no_query_step":
                    self._emit(
                        "step.search_alignment",
                        {
                            "theorem": theorem,
                            "step": step.index,
                            "category": search_alignment,
                            "detail": search_alignment_detail,
                            "search_query": step.search_query,
                            "tactic": tactic[:200],
                        },
                    )
                judge_memory_query = self._build_memory_query(
                    agent=IdeaAgent.JUDGE_AGENT,
                    theorem=theorem,
                    func=func,
                    statement=statement,
                    goal_text=state_after_text or state_before_text,
                    step=step,
                    last_error=error,
                    recent_tactics=tuple(recent_tactics[-5:]),
                )
                self._start_memory_prefetch(judge_memory_query)
                judge_memory_context = self._memory_attachment(
                    IdeaAgent.JUDGE_AGENT, query=judge_memory_query
                )
                judgment = self.idea_agent.evaluate(
                    idea=idea,
                    step=step,
                    tactic=tactic,
                    state_before_text=state_before_text,
                    state_after_text=state_after_text,
                    proof_finished=proof_done,
                    error=error,
                    retry_count=tactic_retries,
                    revision_count=idea_revisions,
                    recent_tactics=tuple(recent_tactics[-5:]),
                    already_loaded=set(session.activated_ever),
                    force_load=session.consume_force_load(IdeaAgent.JUDGE_AGENT),
                    extra_resources=session.consume_resources(IdeaAgent.JUDGE_AGENT),
                    memory_context=judge_memory_context,
                )
                new_skills = self._absorb_skill_telemetry(
                    session,
                    agent=IdeaAgent.JUDGE_AGENT,
                    theorem=theorem,
                    activated=self.idea_agent.last_activated_skills,
                    skipped=self.idea_agent.last_skipped_skills,
                    load_skills=self.idea_agent.last_load_skill_requests,
                    load_resources=self.idea_agent.last_load_resource_requests,
                    tokens=self.idea_agent.last_prompt_tokens,
                    notes=self.idea_agent.last_assembly_notes,
                )
                # ``unplanned_query`` is a structural plan defect — prove-agent
                # had to issue a Search/Check/Print that the planner had not
                # foreseen. We always force a revise_idea here so the planner
                # adds the (now-known) query as a real step. Other
                # search-alignment categories are left for the judge to
                # weigh against the rest of the state.
                if (
                    search_alignment == "unplanned_query"
                    and not proof_done
                    and not error
                    and judgment.verdict not in ("revise_idea",)
                ):
                    judgment = IdeaJudgment(
                        verdict="revise_idea",
                        reason=(
                            "plan 漏规划了「先搜索 lemma」步骤，prove-agent 主动发起了 "
                            f"`{tactic.strip()[:160]}` 这条信息查询。请在 revised_step 中"
                            "把这次实际发出的查询写进 search_query，并把搜索结果作为"
                            "下一步的输入。"
                        ),
                        revised_step={
                            "description": (
                                "在主推理之前先做一次明确规划的 lemma 搜索，把候选 lemma "
                                "的真实存在性确认下来再继续推进；不要把信息查询和实质 "
                                "tactic 混在同一个 step 里。"
                            ),
                            "expected_tactic": tactic.strip()[:200],
                            "search_query": tactic.strip()[:200],
                            "expected_state_change": (
                                "rocq-mcp 返回该查询的结果（候选 lemma 列表 / 类型签名 / "
                                "定义体），proof state 不变；下一步根据结果决定使用哪条 "
                                "候选或缩短关键词重查。"
                            ),
                            "rationale": (
                                "lemma 搜索属于「信息收集」类 step，必须显式规划，否则"
                                "judge 无法判定 prove-agent 是否照计划行事，且后续步骤"
                                "可能基于不存在的 lemma 名继续展开。"
                            ),
                            "key_hints": [
                                "search_query 与 expected_tactic 必须等价（去多余空格后字符串相等）。",
                                "下一轮 step 只依赖此次查询返回的真实候选；不要预设结果。",
                            ],
                        },
                    )
                # Implicit rollback request (fix a/c): if the judge keeps saying
                # the route is doomed / a precondition was lost while still only
                # asking to revise or retry the current step, escalate to an
                # explicit rollback after the second such signal.
                if (
                    judgment.verdict in ("revise_idea", "retry_tactic")
                    and not proof_done
                    and _looks_unprovable(judgment.reason)
                ):
                    unprovable_signals += 1
                    if unprovable_signals >= 2:
                        idea.log_note(
                            f"step {step.index}: idea-agent 连续 {unprovable_signals} "
                            "次判定路线不可证/前件丢失，升级为 request_rollback"
                        )
                        judgment = IdeaJudgment(
                            verdict="request_rollback",
                            reason=judgment.reason,
                            revised_step=judgment.revised_step,
                            hint=judgment.hint,
                        )
                step.add_attempt(
                    kind="tactic",
                    status="checked",
                    tactic=tactic,
                    raw_response=_clip(suggestion.raw_response),
                    error=_clip(error),
                    verdict=judgment.verdict,
                    judgment_reason=_clip(judgment.reason),
                    proof_finished=proof_done,
                    state_before=_clip(state_before_text),
                    state_after=_clip(state_after_text),
                    retry=tactic_retries,
                    revision=idea_revisions,
                )
                attempt_cache.record(
                    kind="tactic",
                    text=tactic,
                    status="checked",
                    error=error,
                    verdict=judgment.verdict,
                )
                self.store.save(idea)
                if new_skills:
                    idea.log_note(
                        f"skills activated ({IdeaAgent.JUDGE_AGENT}): "
                        f"{', '.join(new_skills)}"
                    )
                self._emit(
                    "step.judgment",
                    {
                        "theorem": theorem,
                        "step": step.index,
                        "verdict": judgment.verdict,
                        "reason": judgment.reason,
                    },
                )

                if error and not proof_done and judgment.verdict in {"match", "accept_diff"}:
                    prev_failures.append(
                        {
                            "tactic": tactic,
                            "error": (
                                "Rocq returned an error, so this step cannot be "
                                f"accepted as progress even if the judge said "
                                f"{judgment.verdict}: {error}"
                            ),
                        }
                    )
                    tactic_retries += 1
                    hint = (
                        "The previous tactic returned a Rocq error and did not "
                        "produce a valid new proof state. Do not output DONE; "
                        "emit a corrected tactic for the current goal."
                    )
                    if tactic_retries > max_retry:
                        idea_revisions += 1
                        IdeaAgent.apply_revision(step, judgment.revised_step)
                        idea.log_note(
                            f"step {step.index}: erroneous accepted step exhausted "
                            "retry budget, escalating to idea revision"
                        )
                        self.store.save(idea)
                        tactic_retries = 0
                        prev_failures = []
                        if idea_revisions > max_revise:
                            return _finalize(TheoremOutcome(
                                theorem=theorem,
                                status="failed",
                                iterations=iterations,
                                error="both retry and revision budgets exhausted",
                                idea_path=str(idea_path),
                            ))
                        idea = self._extend_plan(
                            idea,
                            state,
                            func,
                            theorem,
                            idea_context,
                            session=session,
                            replan_reason=(
                                f"Step {step.index} was incorrectly judged as "
                                f"{judgment.verdict}, but Rocq returned an error: "
                                f"{error}. Replace the current and later steps."
                            ),
                        )
                        self.store.save(idea)
                        break
                    continue

                # Handle proof completion. Some rocq-mcp paths report
                # "no goals" without setting proof_finished, so treat the
                # empty-goal state as a completion signal too.
                if proof_done:
                    return _complete_success(
                        proof_state=new_state,
                        step=step,
                        tactic=tactic,
                        reason=(
                            f"step {step.index} completed; "
                            f"proof_finished={new_state.proof_finished}, "
                            f"goal_count={new_state.goal_count}"
                        ),
                    )

                if judgment.verdict == "match":
                    step.mark_completed(tactic)
                    state = new_state
                    self.store.save(idea)
                    self._emit("step.done", {"theorem": theorem, "step": step.index})
                    break

                if judgment.verdict == "accept_diff":
                    IdeaAgent.apply_revision(step, judgment.revised_step)
                    step.mark_completed(tactic)
                    state = new_state
                    idea.log_note(
                        f"step {step.index} accepted with revised expectation; "
                        "replanning subsequent steps"
                    )
                    idea = self._extend_plan(
                        idea,
                        state,
                        func,
                        theorem,
                        idea_context,
                        session=session,
                        replan_reason=(
                            "The previous step succeeded but changed the proof "
                            "state differently than expected. Replan all remaining "
                            "steps from the current rocq-mcp state; do not keep "
                            "stale future steps from the old plan."
                        ),
                    )
                    self.store.save(idea)
                    self._emit(
                        "step.done_revised",
                        {"theorem": theorem, "step": step.index},
                    )
                    break

                if judgment.verdict == "request_rollback":
                    # Explicit rollback channel (fix c): idea-agent asked the
                    # orchestrator to undo an earlier wrong commitment rather
                    # than (uselessly) revising the current step or hoping
                    # prove-agent emits a forbidden ``Abort.``.
                    rollback = _try_rollback_and_replan(
                        current_step=step,
                        origin_reason=(
                            "idea-agent 显式请求回退："
                            f"{(judgment.reason or '更早步骤走错路，前件丢失')[:200]}"
                        ),
                    )
                    if rollback is not None:
                        state, idea = rollback
                        rounds_without_progress = 0
                        last_progress_state_id = state.state_id
                        unprovable_signals = 0
                        tactic_retries = 0
                        idea_revisions = 0
                        prev_failures = []
                        hint = ""
                        break
                    # Nothing to rewind to (already rolled back once, or no
                    # eligible predecessor): degrade to an in-place revise so we
                    # still attempt to recover this step.
                    idea.log_note(
                        f"step {step.index}: 请求回退但无可回退目标，降级为 revise_idea"
                    )
                    judgment = IdeaJudgment(
                        verdict="revise_idea",
                        reason=judgment.reason,
                        revised_step=judgment.revised_step,
                        hint=judgment.hint,
                    )

                if judgment.verdict == "revise_idea":
                    idea_revisions += 1
                    IdeaAgent.apply_revision(step, judgment.revised_step)
                    idea.log_note(
                        f"step {step.index} revised ({idea_revisions}/{max_revise}): "
                        f"{judgment.reason}"
                    )
                    self.store.save(idea)
                    if idea_revisions > max_revise:
                        # Before giving up, try a one-shot rollback to before
                        # the most recent structural predecessor (an earlier
                        # ``assert (...)`` / ``pose proof`` / ... whose
                        # commitment may be the actual root cause).
                        rollback = _try_rollback_and_replan(
                            current_step=step,
                            origin_reason=(
                                f"{max_revise} 轮重规划仍卡在 revise_idea"
                            ),
                        )
                        if rollback is not None:
                            state, idea = rollback
                            tactic_retries = 0
                            idea_revisions = 0
                            prev_failures = []
                            hint = ""
                            break
                        idea.log_note(
                            f"step {step.index} abandoned: exceeded max_idea_revisions"
                        )
                        self.store.save(idea)
                        return _finalize(TheoremOutcome(
                            theorem=theorem,
                            status="failed",
                            iterations=iterations,
                            error="idea revisions exhausted",
                            idea_path=str(idea_path),
                        ))
                    idea = self._extend_plan(
                        idea,
                        state,
                        func,
                        theorem,
                        idea_context,
                        session=session,
                        replan_reason=(
                            f"Step {step.index} was judged unsuitable: "
                            f"{judgment.reason}. Replan from the unchanged current "
                            "rocq-mcp state. Preserve only completed steps before "
                            "this point; replace the current and later steps."
                        ),
                    )
                    self.store.save(idea)
                    # State unchanged; restart the outer loop so it picks up
                    # the newly generated replacement step instead of the stale
                    # step object captured before replanning.
                    hint = judgment.hint
                    break

                # retry_tactic
                prev_failures.append({"tactic": tactic, "error": error or judgment.reason})
                tactic_retries += 1
                hint = judgment.hint
                if tactic_retries > max_retry:
                    # Escalate to an idea revision before giving up.
                    idea_revisions += 1
                    IdeaAgent.apply_revision(step, judgment.revised_step)
                    idea.log_note(
                        f"step {step.index}: {max_retry} tactic retries exhausted, "
                        f"escalating to idea revision"
                    )
                    self.store.save(idea)
                    tactic_retries = 0
                    prev_failures = []
                    if idea_revisions > max_revise:
                        # Try one-shot rollback before declaring failure.
                        rollback = _try_rollback_and_replan(
                            current_step=step,
                            origin_reason=(
                                f"tactic retries 和 revisions 都耗尽 "
                                f"(retry>{max_retry}, revise>{max_revise})"
                            ),
                        )
                        if rollback is not None:
                            state, idea = rollback
                            tactic_retries = 0
                            idea_revisions = 0
                            prev_failures = []
                            hint = ""
                            break
                        return _finalize(TheoremOutcome(
                            theorem=theorem,
                            status="failed",
                            iterations=iterations,
                            error="both retry and revision budgets exhausted",
                            idea_path=str(idea_path),
                        ))
                    idea = self._extend_plan(
                        idea,
                        state,
                        func,
                        theorem,
                        idea_context,
                        session=session,
                        replan_reason=(
                            f"Step {step.index} exhausted tactic retries. "
                            "Generate a replacement current step and fresh "
                            "follow-up steps from the current rocq-mcp state."
                        ),
                    )
                    self.store.save(idea)
                    break
                # loop back and try again
                continue

            # If the inner loop broke out because we ran out of budget, abort.
            if iterations > max_steps:
                break

        # Fell out of loop without a completion signal.
        idea.status = "failed"
        self.store.save(idea)
        self._emit("theorem.giveup", {"theorem": theorem, "iterations": iterations})
        return _finalize(TheoremOutcome(
            theorem=theorem,
            status="failed",
            iterations=iterations,
            error="exhausted step budget without reaching proof completion",
            idea_path=str(idea_path),
        ))

    # ------------------------------------------------------------------
    # Helpers
    # ------------------------------------------------------------------

    def _try_step_rollback(
        self,
        *,
        idea: ProofIdea,
        current_step: ProofStep,
        step_state_history: dict[int, ProofState],
        rollback_allowed: bool,
        current_state: ProofState | None = None,
    ) -> tuple[ProofState | None, ProofStep | None]:
        """Attempt a rollback to before a collapsing/structural predecessor.

        When a step has exhausted its idea-revision budget, the root cause is
        often *not* the current step itself but an earlier completed step that
        introduced a structural commitment (e.g. ``assert (Hbind : safeExec
        ...)`` from zero, ``pose proof H0 as ...``) which the planner now
        cannot escape from within the current step's local search.

        This helper looks for the most recent such predecessor that *also*
        has a recorded pre-state in ``step_state_history``. If found, it
        returns the rewound :class:`ProofState` and the predecessor step
        (caller is responsible for marking steps cancelled, resetting budgets,
        and calling :meth:`_extend_plan`).

        Returns ``(None, None)`` when rollback is not available (budget
        exhausted, no structural predecessor with a recorded state, etc.).
        """
        if not rollback_allowed:
            return None, None

        recorded = sorted(step_state_history)

        def _state_entering_after(idx: int) -> ProofState | None:
            """The proof state the proof was in *after* step ``idx`` ran.

            Approximated by the pre-state recorded for the next executed step;
            if ``idx`` was the most recent recorded step, fall back to the live
            ``current_state`` the caller is stuck on.
            """
            for j in recorded:
                if j > idx:
                    return step_state_history[j]
            return current_state

        completed = sorted(
            (
                s
                for s in idea.steps
                if s.status == "completed" and s.index < current_step.index
            ),
            key=lambda s: s.index,
        )

        # Primary selector (state comparison): the *earliest* completed step
        # after which the context demonstrably collapsed (lost hypotheses /
        # pure-fact preconditions / safeExec assumptions). This catches
        # information-losing tactics (``entailer!``, ``pre_process``, ...)
        # regardless of their text, which is exactly the "走错路丢前件" case.
        for predecessor in completed:
            before = step_state_history.get(predecessor.index)
            if before is None or before.state_id is None:
                continue
            after = _state_entering_after(predecessor.index)
            if after is None:
                continue
            if _state_lost_information(before, after):
                return before, predecessor

        # Secondary selector (tactic text): most recent completed step whose
        # tactic introduced a structural commitment or is a known
        # state-collapsing tactic. Used only when state comparison found
        # nothing (e.g. snapshots too coarse to see the loss).
        for predecessor in reversed(idea.steps):
            if predecessor.index >= current_step.index:
                continue
            if predecessor.status != "completed":
                continue
            if not (
                _is_structural_tactic(predecessor.actual_tactic)
                or _is_collapse_tactic(predecessor.actual_tactic)
            ):
                continue
            rewound = step_state_history.get(predecessor.index)
            if rewound is None or rewound.state_id is None:
                continue
            return rewound, predecessor
        return None, None

    @staticmethod
    def _apply_rollback(
        *,
        idea: ProofIdea,
        predecessor: ProofStep,
        current_step: ProofStep,
        step_state_history: dict[int, ProofState],
    ) -> None:
        """Mark predecessor and all later steps as cancelled in-place.

        ``_extend_plan`` preserves only ``status == "completed"`` steps, so
        the cancelled ones are dropped from the next plan. Indices of newly
        generated follow-up steps will then take over starting at
        ``predecessor.index``.
        """
        for s in idea.steps:
            if s.index >= predecessor.index:
                s.status = "cancelled"
                s.revisions.append(
                    f"[rollback] step originally at index {s.index} cancelled to "
                    f"unwind step {predecessor.index}'s structural commitment "
                    f"(`{(predecessor.actual_tactic or '').strip()[:120]}`)"
                )
        # Drop stale history for cancelled steps so a future rollback (if we
        # ever expand to multi-shot) doesn't accidentally reuse them.
        stale = [
            idx for idx in step_state_history if idx >= predecessor.index
        ]
        for idx in stale:
            step_state_history.pop(idx, None)

    def _extend_plan(
        self,
        idea: ProofIdea,
        state: ProofState,
        func: str,
        theorem: str,
        context_blocks: dict,
        *,
        session: "_SkillSession | None" = None,
        replan_reason: str = "",
    ) -> ProofIdea:
        """Ask idea-agent for fresh steps from the current proof state.

        Completed steps are preserved as an immutable prefix.  Every pending
        step from the old plan is replaced, because those steps were planned
        against an earlier proof state and may no longer be coherent after an
        idea revision or an accepted unexpected transition.
        """
        # Provide the most recent goal as context so the follow-up is grounded.
        extras = dict(context_blocks)
        extras["剩余目标 (rocq-mcp)"] = state.format_goals(max_goals=3)
        if replan_reason:
            extras["重规划原因"] = replan_reason
        already = set(session.activated_ever) if session else set()
        force = session.consume_force_load(IdeaAgent.PLAN_AGENT) if session else set()
        resources = (
            session.consume_resources(IdeaAgent.PLAN_AGENT) if session else []
        )
        memory_query = self._build_memory_query(
            agent=IdeaAgent.PLAN_AGENT,
            theorem=theorem,
            func=func,
            statement=idea.goal,
            goal_text=state.format_goals(max_goals=3),
        )
        self._start_memory_prefetch(memory_query)
        memory_context = self._memory_attachment(
            IdeaAgent.PLAN_AGENT, query=memory_query
        )
        # Snapshot before calling generate_plan: IdeaAgent.generate_plan mutates
        # its existing_idea argument, so passing the live object would erase
        # completed steps before we get a chance to append fresh follow-up
        # steps. This was the cause of abrupt "whole plan changed" artifacts
        # after plan exhaustion.
        completed = [copy.deepcopy(s) for s in idea.steps if s.status == "completed"]
        previous_final_proof = idea.final_proof
        existing_snapshot = copy.deepcopy(idea)

        new_idea = self.idea_agent.generate_plan(
            theorem=theorem,
            statement=idea.goal,
            initial_goal=state.format_goals(max_goals=3),
            func=func,
            context_blocks=extras,
            existing_idea=existing_snapshot,
            already_loaded=already,
            force_load=force,
            extra_resources=resources,
            memory_context=memory_context,
        )
        if session is not None:
            new_skills = self._absorb_skill_telemetry(
                session,
                agent=IdeaAgent.PLAN_AGENT,
                theorem=theorem,
                activated=self.idea_agent.last_activated_skills,
                skipped=self.idea_agent.last_skipped_skills,
                load_skills=self.idea_agent.last_load_skill_requests,
                load_resources=self.idea_agent.last_load_resource_requests,
                tokens=self.idea_agent.last_prompt_tokens,
                notes=self.idea_agent.last_assembly_notes,
            )
            if new_skills:
                new_idea.log_note(
                    f"skills activated ({IdeaAgent.PLAN_AGENT}): "
                    f"{', '.join(new_skills)}"
                )
        # Preserve already-completed steps from the old plan; append the fresh
        # follow-up steps generated for the current residual goal.
        fresh = new_idea.steps
        for i, step in enumerate(fresh, start=len(completed) + 1):
            step.index = i
        new_idea.steps = completed + fresh
        new_idea.final_proof = previous_final_proof
        return new_idea

    def _build_memory_query(
        self,
        *,
        agent: str,
        theorem: str,
        func: str,
        statement: str = "",
        goal_text: str = "",
        step: ProofStep | None = None,
        last_error: str = "",
        recent_tactics: tuple[str, ...] = (),
    ) -> MemoryQuery:
        return MemoryQuery(
            agent=agent,
            theorem=theorem,
            func=func,
            statement=statement,
            goal_text=goal_text,
            step_description=step.description if step else "",
            step_expected_tactic=step.expected_tactic if step else "",
            step_expected_state_change=step.expected_state_change if step else "",
            last_error=last_error,
            recent_tactics=recent_tactics,
            related_memory_ids=step.memory_refs() if step else (),
        )

    def _start_memory_prefetch(self, query: MemoryQuery) -> None:
        if self.memory is None:
            return
        try:
            with self._memory_lock:
                self.memory.start_prefetch(query)
            self._emit(
                "memory.prefetch",
                {
                    "agent": query.agent,
                    "theorem": query.theorem,
                },
            )
        except Exception:
            log.debug("memory prefetch scheduling failed", exc_info=True)

    def _memory_attachment(self, agent: str, *, query: MemoryQuery) -> str:
        if self.memory is None:
            return ""
        try:
            with self._memory_lock:
                text = self.memory.attachment_for_agent(agent, query=query)
            if text:
                self._emit(
                    "memory.attached",
                    {
                        "agent": agent,
                        "theorem": query.theorem,
                        "chars": len(text),
                    },
                )
            return text
        except Exception:
            log.debug("memory attachment failed", exc_info=True)
            return ""

    def _absorb_skill_telemetry(
        self,
        session: _SkillSession,
        *,
        agent: str,
        theorem: str,
        activated: tuple[str, ...],
        skipped: tuple[str, ...],
        load_skills: tuple[str, ...],
        load_resources: tuple[tuple[str, str], ...],
        tokens: int,
        notes: tuple[str, ...] = (),
    ) -> list[str]:
        """Record telemetry from one agent call into the session.

        Side-effects:

        * updates the per-skill activation counter on ``session``;
        * queues explicit ``<load_skill>`` / ``<load_resource>`` requests
          for that agent's *next* turn;
        * emits ``skill.activated`` for first-time activations and
          ``skill.requested`` whenever an agent asks for more.
        """
        new_first_time = session.record_activations(agent, activated)
        if new_first_time:
            self._emit(
                "skill.activated",
                {
                    "theorem": theorem,
                    "agent": agent,
                    "skills": new_first_time,
                    "tokens": tokens,
                },
            )
        if skipped:
            self._emit(
                "skill.skipped",
                {
                    "theorem": theorem,
                    "agent": agent,
                    "skills": list(skipped),
                    "notes": list(notes),
                },
            )
        if load_skills:
            session.queue_load_skills(agent, load_skills)
            self._emit(
                "skill.requested",
                {
                    "theorem": theorem,
                    "agent": agent,
                    "skills": list(load_skills),
                    "kind": "force_load",
                },
            )
        if load_resources:
            session.queue_resources(agent, load_resources)
            self._emit(
                "skill.requested",
                {
                    "theorem": theorem,
                    "agent": agent,
                    "resources": list(load_resources),
                    "kind": "resource",
                },
            )
        # Cheap canary against trigger pollution: warn if a skill has
        # activated >12 times in this theorem (likely a too-broad rule).
        for name, count in session.activation_counts.items():
            if count == 13:
                log.warning(
                    "skill %s activated >12 times in theorem %s — "
                    "consider narrowing its triggers",
                    name, theorem,
                )
        return new_first_time

    @staticmethod
    def _collect_tactics(idea: ProofIdea) -> list[str]:
        tactics: list[str] = []
        for step in idea.steps:
            tac = (step.actual_tactic or "").strip()
            if tac and not tac.startswith("("):  # skip "(skipped ...)" markers
                tactics.append(tac)
        return tactics

    def _build_file_context(
        self,
        manual_path: Path,
        theorems: list[str],
        short_by_full: dict[str, str] | None = None,
    ) -> dict:
        """Prefetch expensive, file-level context once per prove_file call."""
        ctx: dict = {}
        try:
            lib_dir = self.project.verify_root / "lib"
            ctx["lib_index"] = build_lib_lemma_index(lib_dir)
        except Exception as e:
            log.debug("build_lib_lemma_index failed: %s", e)
            ctx["lib_index"] = ""

        # Use the project helper so we pick the right goal file for both
        # ``*_proof_manual.v`` and ``*_strategy_proof.v``.
        goal_file = self.project.goal_file_of(manual_path)
        goal_text = ""
        if goal_file.exists():
            try:
                goal_text = goal_file.read_text(encoding="utf-8")
            except OSError:
                goal_text = ""
        short_by_full = short_by_full or {}
        defs_by_theorem: dict[str, str] = {}
        for t in theorems:
            short = short_by_full.get(t) or strip_proof_of(t)
            # Goal file defines the *short* name (without proof_of_ prefix).
            defs_by_theorem[t] = extract_lemma_definitions(goal_text, [short])
        ctx["definitions_by_theorem"] = defs_by_theorem
        ctx["short_by_full"] = short_by_full
        return ctx

    def _rewrite_admitted_with_proof(
        self,
        manual_path: Path,
        theorem: str,
        tactics: list[str],
    ) -> None:
        """Replace the ``Admitted.`` for ``theorem`` with an actual proof."""
        if not tactics:
            return
        text = manual_path.read_text(encoding="utf-8")
        new_text, changed = _substitute_admitted(text, theorem, tactics)
        if not changed:
            log.warning(
                "Could not find Admitted for %s in %s — skipping rewrite",
                theorem,
                manual_path,
            )
            return
        manual_path.write_text(new_text, encoding="utf-8")
        self._emit("file.patched", {"theorem": theorem, "file": str(manual_path)})

    def _emit(self, name: str, payload: dict) -> None:
        try:
            self._on_event(name, payload)
        except Exception:  # pragma: no cover - observer errors never block loop
            log.debug("event observer failed for %s", name, exc_info=True)


# ---------------------------------------------------------------------------
# Completion helpers
# ---------------------------------------------------------------------------


def _proof_state_effectively_finished(proof_state: ProofState) -> bool:
    """Return True only for authoritative theorem completion.

    ``goal_count == 0`` is *not* enough: rocq-mcp can report no current goals
    after closing an ``assert``/focused subproof while the outer theorem still
    has a pending goal.  Accept only the raw theorem-completion flag.
    """
    if _proof_state_has_error(proof_state):
        return False
    return bool(proof_state.proof_finished)


def _proof_state_ambiguous_no_goals(proof_state: ProofState) -> bool:
    """Return True for no-goal states that are not theorem completion."""
    if _proof_state_has_error(proof_state):
        return False
    return (
        not proof_state.proof_finished
        and proof_state.goal_count == 0
    )


def _proof_state_has_error(proof_state: ProofState) -> bool:
    """Return True when rocq-mcp returned an error instead of a valid state."""

    raw = proof_state.raw or {}
    if isinstance(raw.get("error"), str) and raw["error"].strip():
        return True
    if isinstance(raw.get("stderr"), str) and raw["stderr"].strip():
        return True
    if proof_state.stale_warning:
        return True
    return False


# ---------------------------------------------------------------------------
# Text manipulation helpers
# ---------------------------------------------------------------------------


_LEMMA_HEADER_RE = re.compile(
    r"(?P<kw>Lemma|Theorem|Corollary|Proposition|Fact|Remark)\s+"
    r"(?P<name>[A-Za-z0-9_']+)\s*[:\s]",
)


def _split_coq_sentences(line: str) -> list[str]:
    """Split one proof-script line into Coq sentences.

    A sentence boundary is a ``.`` at paren-depth 0, outside strings, followed
    by whitespace or end of line.  Qualified names (``Z.eqb_neq``) and dots
    inside parentheses/strings are not boundaries.
    """
    sentences: list[str] = []
    depth = 0
    in_str = False
    start = 0
    for i, ch in enumerate(line):
        if in_str:
            if ch == '"':
                in_str = False
        elif ch == '"':
            in_str = True
        elif ch == "(":
            depth += 1
        elif ch == ")":
            depth = max(depth - 1, 0)
        elif ch == "." and depth == 0:
            if i + 1 >= len(line) or line[i + 1] in " \t":
                sentence = line[start : i + 1].strip()
                if sentence:
                    sentences.append(sentence)
                start = i + 1
    tail = line[start:].strip()
    if tail:
        sentences.append(tail)
    return sentences


def _tactic_lines(tactics: list[str] | tuple[str, ...] | str) -> list[str]:
    """Return non-empty proof-script *sentences* from one tactic or many.

    Sentences — not raw lines — are the canonical unit: rocq-mcp records
    accepted tactics one sentence per entry, while an agent's final block may
    pack several sentences on a single line (``subst. entailer!.``).  Without
    sentence-level normalisation the duplicate-suffix detection in
    ``_sanitize_completed_tactics`` cannot match the two spellings and the
    patched file gains a duplicated proof tail (``No such goal.``).  Splitting
    also lets the terminator filter catch ``Admitted.``/``Qed.`` hidden inside
    combined lines such as ``admit. Admitted.``.
    """
    if isinstance(tactics, str):
        items = [tactics]
    else:
        items = list(tactics)
    dropped = {"DONE", "Proof.", "Qed.", "Admitted.", "Abort."}
    sentences: list[str] = []
    for tactic in items:
        for line in str(tactic or "").splitlines():
            stripped = line.strip()
            if not stripped or stripped == "DONE":
                continue
            for sentence in _split_coq_sentences(stripped):
                if sentence in dropped:
                    continue
                sentences.append(sentence)
    return sentences


def _tactic_lines_are_suffix(tactics: list[str], tactic: str) -> bool:
    """Return True when ``tactic`` is already represented at the proof tail."""
    existing = _tactic_lines(tactics)
    new = _tactic_lines(tactic)
    return bool(new) and len(existing) >= len(new) and existing[-len(new):] == new


def _sanitize_completed_tactics(tactics: list[str]) -> list[str]:
    """Flatten proof tactics into sentences and drop duplicated suffixes.

    rocq-mcp may report ``proof_tactics`` as individual Coq sentences, while
    the final accepted tactic can be a multi-sentence block (possibly packed
    on one line, e.g. ``subst. entailer!.``).  Appending that block after
    completion duplicates the proof tail and makes the patched file fail with
    ``No such goal``.  ``_tactic_lines`` normalises both spellings to one
    sentence per entry, so the repeated-suffix trim below catches the
    duplication regardless of the original line layout.

    Do *not* collapse a single repeated sentence: two adjacent identical
    tactics can be semantically necessary, e.g. closing the two branches
    produced by ``derivable1_orp_elim`` with ``entailer!; congruence.``.  The
    original sanitizer removed that legitimate second branch and produced an
    incomplete proof for ``common_strategy11_correctness``.
    """
    lines = _tactic_lines(tactics)
    changed = True
    while changed:
        changed = False
        n = len(lines)
        for width in range(n // 2, 1, -1):
            if lines[n - 2 * width : n - width] == lines[n - width : n]:
                del lines[n - width : n]
                changed = True
                break
    return lines


def _extract_lemma_statement(text: str, theorem: str) -> str:
    """Return everything from the Lemma header up to and including ``.``.

    Falls back to empty string if the header cannot be located.
    """
    for m in _LEMMA_HEADER_RE.finditer(text):
        if m.group("name") != theorem:
            continue
        start = m.start()
        # find the end of the statement (first `.` outside parens/strings)
        depth = 0
        in_str = False
        i = m.end()
        while i < len(text):
            ch = text[i]
            if in_str:
                if ch == '"':
                    in_str = False
            elif ch == '"':
                in_str = True
            elif ch == "(":
                depth += 1
            elif ch == ")":
                depth = max(depth - 1, 0)
            elif ch == "." and depth == 0:
                # Confirm it's an ending period (followed by whitespace/eof)
                if i + 1 >= len(text) or text[i + 1] in " \n\r\t":
                    return text[start : i + 1]
            i += 1
        return text[start:]
    return ""


def _extract_existing_proof_prefix(text: str, theorem: str) -> str:
    """Return tactics already written between a theorem header and Admitted/Qed.

    Manual VC files often contain a useful skeleton such as
    ``pre_process_default. Admitted.``. Showing that skeleton to idea-agent
    makes the plan preserve project-specific preprocessors instead of
    falling back to generic tutorial tactics.
    """
    for m in _LEMMA_HEADER_RE.finditer(text):
        if m.group("name") != theorem:
            continue
        search_end = len(text)
        nxt = _LEMMA_HEADER_RE.search(text, m.end())
        if nxt is not None:
            search_end = nxt.start()
        stmt_end = _statement_end(text, m.end())
        if stmt_end is None:
            return ""
        region = text[stmt_end + 1: search_end]
        end = re.search(r"\b(Admitted|Qed)\s*\.", region)
        if end is None:
            return ""
        body = region[:end.start()].strip()
        if body.startswith("Proof."):
            body = body[len("Proof."):].strip()
        return body
    return ""


def _extract_query_preamble(text: str) -> str:
    """Extract imports/scopes from the file header for rocq_query fallback."""
    lines: list[str] = []
    for line in text.splitlines():
        stripped = line.strip()
        if not stripped:
            lines.append(line)
            continue
        if _LEMMA_HEADER_RE.match(stripped):
            break
        if (
            stripped.startswith("Require ")
            or stripped.startswith("From ")
            or stripped.startswith("Import ")
            or stripped.startswith("Export ")
            or stripped.startswith("Local Open Scope ")
            or stripped.startswith("Open Scope ")
        ):
            lines.append(line)
    return "\n".join(lines).strip()


def _local_coq_query(
    query: str,
    *,
    project: VerificationProject,
    current_file: Path,
    limit: int = 80,
) -> str:
    """Best-effort local fallback for Rocq ``Search``/``Check`` failures.

    ``rocq_query`` currently fails in some StringLib interactive contexts with
    ``JLang.Point.t.offset``. This fallback does not try to prove scope
    visibility; it scans the same project and external SL library files that
    are on the Coq load path and returns real Coq declarations. That is still
    much better than returning only the transport error to prove-agent.
    """
    kind, terms = _parse_local_query_terms(query)
    if not terms:
        return ""

    files = list(_local_query_files(project, current_file))
    exact = terms[0] if kind in {"check", "print", "about", "locate"} else ""
    hits: list[tuple[int, str]] = []
    for vf in files:
        try:
            text = vf.read_text(encoding="utf-8", errors="replace")
        except OSError:
            continue
        for name, statement in _iter_coq_declarations(text):
            hay = f"{name}\n{statement}".lower()
            if exact:
                if name != exact:
                    continue
                score = 10_000
            else:
                score = _local_query_score(name, hay, terms)
                if score <= 0:
                    continue
            rel = _display_path(vf, project)
            sig = " ".join(statement.split())
            hits.append((score, f"- `{name}` ({rel})\n  ```coq\n  {sig}\n  ```"))

    if not hits:
        return (
            "[local-search fallback]\n"
            f"No local declarations matched terms={terms!r} for query: {query.strip()}"
        )

    hits.sort(key=lambda item: (-item[0], item[1]))
    body = "\n".join(item[1] for item in hits[:limit])
    more = "" if len(hits) <= limit else f"\n... ({len(hits) - limit} more local matches)"
    return (
        "[local-search fallback: rocq_query failed, using project/local .v declarations]\n"
        f"query: {query.strip()}\n"
        f"terms: {', '.join(terms)}\n"
        f"matches: {len(hits)}\n"
        + body
        + more
    )


def _parse_local_query_terms(query: str) -> tuple[str, list[str]]:
    text = query.strip().rstrip(".")
    m = re.match(r"^(Search|Check|Print|About|Locate)\b\s*(.*)$", text, re.I | re.S)
    if not m:
        return "", []
    kind = m.group(1).lower()
    rest = m.group(2)
    quoted = re.findall(r'"([^"]+)"', rest)
    rest = re.sub(r'"[^"]+"', " ", rest)
    words = re.findall(r"[A-Za-z_][A-Za-z0-9_']*", rest)
    terms = quoted + words
    stop = {
        "Search",
        "Check",
        "Print",
        "About",
        "Locate",
        "forall",
        "fun",
        "Type",
        "Prop",
    }
    cleaned: list[str] = []
    for term in terms:
        t = term.strip()
        if not t or t in stop or t == "_":
            continue
        if len(t) < 2 and not t.isupper():
            continue
        if t not in cleaned:
            cleaned.append(t)
    return kind, cleaned


def _local_query_files(
    project: VerificationProject,
    current_file: Path,
) -> Iterable[Path]:
    seen: set[Path] = set()

    def add(path: Path) -> Iterable[Path]:
        try:
            resolved = path.resolve()
        except OSError:
            return []
        if resolved in seen or not resolved.exists() or resolved.suffix != ".v":
            return []
        seen.add(resolved)
        return [resolved]

    for p in add(current_file):
        yield p

    roots = [
        project.lib_dir,
        project.verify_root / "VC",
        project.sl_dir / "SeparationLogic",
        project.sl_dir,
    ]
    for root in roots:
        if not root.exists():
            continue
        files = sorted(root.rglob("*.v")) if root.is_dir() else [root]
        for vf in files:
            # Skip generated build products and very noisy vendored examples
            # only after the project files and core SL library have had a chance.
            if "/examples/" in str(vf) and root == project.sl_dir:
                continue
            for p in add(vf):
                yield p


def _iter_coq_declarations(text: str) -> Iterable[tuple[str, str]]:
    lines = text.splitlines()
    i = 0
    while i < len(lines):
        line = lines[i]
        m = _COQ_DECL_RE.match(line)
        if not m:
            i += 1
            continue
        name = m.group(2)
        chunk = [line.strip()]
        i += 1
        while i < len(lines):
            cur = lines[i]
            if _COQ_DECL_STOP_RE.match(cur) or _COQ_DECL_RE.match(cur):
                break
            stripped = cur.strip()
            if stripped:
                chunk.append(stripped)
            if stripped.endswith("."):
                i += 1
                break
            if len(chunk) >= 40:
                break
            i += 1
        yield name, "\n".join(chunk)


def _local_query_score(name: str, hay: str, terms: list[str]) -> int:
    lowered_terms = [t.lower() for t in terms]
    if not lowered_terms:
        return 0
    all_match = all(t in hay for t in lowered_terms)
    any_match = any(t in hay for t in lowered_terms)
    if not any_match:
        return 0
    score = 100 if all_match else 10
    lname = name.lower()
    for t in lowered_terms:
        if t == lname:
            score += 500
        elif t in lname:
            score += 100
        elif t in hay:
            score += 20
    # Search terms like "merge" and "split" usually indicate the intended
    # lemma suffix; rank exact-name hits above broad signature-only hits.
    for op in ("merge", "split", "length", "tail", "missing", "rec"):
        if op in lowered_terms and op in lname:
            score += 60
    return score


def _display_path(path: Path, project: VerificationProject) -> str:
    for root, prefix in (
        (project.verify_root, ""),
        (project.sl_dir, "SL/"),
    ):
        try:
            return prefix + str(path.resolve().relative_to(root.resolve()))
        except (OSError, ValueError):
            continue
    return str(path)


def _substitute_admitted(
    text: str, theorem: str, tactics: list[str]
) -> tuple[str, bool]:
    """Replace ``Admitted.`` inside the block defining ``theorem``.

    The substitution keeps the existing ``Lemma ... :=`` header and
    everything before ``Admitted.`` intact, then injects::

        Proof.
        <tactics...>
        Qed.

    Returns ``(new_text, changed)``.
    """
    for m in _LEMMA_HEADER_RE.finditer(text):
        if m.group("name") != theorem:
            continue
        # find the admitted token following this header but before any later header
        search_end = len(text)
        nxt = _LEMMA_HEADER_RE.search(text, m.end())
        if nxt is not None:
            search_end = nxt.start()
        region = text[m.start() : search_end]
        admitted = re.search(r"\bAdmitted\s*\.", region)
        if not admitted:
            return text, False

        abs_start = m.start() + admitted.start()
        abs_end = m.start() + admitted.end()

        # Prefer to replace from the preceding "Proof." line if present.
        # If there is no "Proof." keyword (strategy proofs look like
        # ``Lemma foo : bar.\n  pre_process_default.\n  Admitted.``),
        # replace everything that sits between the end of the statement
        # (first ``.`` after the header) and ``Admitted.``.
        proof_match = re.search(r"\bProof\s*\.\s*", text[m.start() : abs_start])
        if proof_match:
            replace_start = m.start() + proof_match.start()
        else:
            stmt_end = _statement_end(text, m.end())
            if stmt_end is not None:
                replace_start = stmt_end + 1  # drop the newline/whitespace too
            else:
                replace_start = abs_start

        sentences = _sanitize_completed_tactics(tactics)
        body = "\n".join(sentences)
        # A script that admits subgoals must never be sealed with ``Qed.``:
        # batch coqc would reject it (or leave an orphan ``Qed.`` behind a
        # leaked ``Admitted.``).  Keep the useful prefix but stay admitted.
        if _tactics_contain_admit(sentences):
            log.warning(
                "Proof script for %s contains admit/give_up — writing "
                "Admitted instead of Qed",
                theorem,
            )
            replacement = "Proof.\n" + body + "\nAdmitted."
        else:
            replacement = "Proof.\n" + body + "\nQed."
        new_text = text[:replace_start] + "\n" + replacement + text[abs_end:]
        return new_text, True
    return text, False


_ADMIT_TOKEN_RE = re.compile(r"\b(?:admit|give_up)\b")


def _tactics_contain_admit(sentences: list[str]) -> bool:
    """Return True when any sentence admits a subgoal (``admit``/``give_up``)."""
    return any(_ADMIT_TOKEN_RE.search(s) for s in sentences)


def _extract_coqc_theorem(error: str) -> str:
    """Extract theorem name from Coq errors like ``(in proof foo): ...``."""
    m = re.search(r"\(in proof\s+([A-Za-z_][A-Za-z0-9_']*)\)", error or "")
    return m.group(1) if m else ""


def _locate_failing_theorem(error: str, text: str) -> str:
    """Locate the theorem a ``coqc`` error refers to.

    ``(in proof X)`` markers only exist for save-time errors ("Attempt to
    save an incomplete proof").  Script errors such as ``No such goal.`` or
    unbound variables report a file location instead, so fall back to mapping
    the reported ``line N`` to the enclosing Lemma/Theorem header in ``text``.
    """
    name = _extract_coqc_theorem(error)
    if name:
        return name
    m = re.search(r"line (\d+)", error or "")
    if not m:
        return ""
    err_line = int(m.group(1))
    enclosing = ""
    for hm in _LEMMA_HEADER_RE.finditer(text):
        header_line = text.count("\n", 0, hm.start()) + 1
        if header_line <= err_line:
            enclosing = hm.group("name")
        else:
            break
    return enclosing


def _reset_theorem_to_admitted(text: str, theorem: str) -> tuple[str, bool]:
    """Reset the whole proof body of ``theorem`` back to a bare ``Admitted.``.

    Used to roll back a broken patch so the file is guaranteed loadable
    again.  The body is replaced up to the *last* proof terminator in the
    block, which also cleans up corrupted scripts such as
    ``admit. Admitted.\\nQed.`` (a leaked ``Admitted.`` followed by an orphan
    ``Qed.``).
    """
    for m in _LEMMA_HEADER_RE.finditer(text):
        if m.group("name") != theorem:
            continue
        search_end = len(text)
        nxt = _LEMMA_HEADER_RE.search(text, m.end())
        if nxt is not None:
            search_end = nxt.start()
        stmt_end = _statement_end(text, m.end())
        if stmt_end is None:
            return text, False
        region = text[stmt_end + 1 : search_end]
        terminals = list(re.finditer(r"\b(?:Qed|Admitted|Abort)\s*\.", region))
        if not terminals:
            return text, False
        abs_end = stmt_end + 1 + terminals[-1].end()
        new_text = text[: stmt_end + 1] + "\nAdmitted." + text[abs_end:]
        if new_text == text:
            return text, False
        return new_text, True
    return text, False


def _statement_end(text: str, start: int) -> int | None:
    """Return the index of the ``.`` that ends the Coq statement starting at ``start``."""
    depth = 0
    in_str = False
    i = start
    while i < len(text):
        ch = text[i]
        if in_str:
            if ch == '"':
                in_str = False
        elif ch == '"':
            in_str = True
        elif ch == "(":
            depth += 1
        elif ch == ")":
            depth = max(depth - 1, 0)
        elif ch == "." and depth == 0:
            if i + 1 >= len(text) or text[i + 1] in " \n\r\t":
                return i
        i += 1
    return None
