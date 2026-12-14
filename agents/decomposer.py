"""The *decomposer* agent — CHiP structured proof decomposition.

CHiP (Contract-checked Hierarchical Proving) turns the idea-agent from a
"linear plan author" into a "recursive decomposer". Instead of a step list,
the decomposer emits a **proof skeleton with holes**: a formal Coq tactic
script where every non-trivial subgoal is abstracted behind a named
``assert (Hk : Pk) by admit.``. Because the skeleton compiles *with every
hole admitted*, each hole's interface (its exact Coq proposition ``Pk``) and
the way the holes recombine to close the top goal are **machine-checked up
front** — the composition step is correct by construction. Filling every
hole therefore completes the whole proof with zero integration risk.

This module owns three responsibilities, all LLM-driven but robust against
model jitter:

* :meth:`Decomposer.triage` — decide whether a theorem is simple enough to
  prove directly (linear loop) or should be decomposed.
* :meth:`Decomposer.propose_skeleton` — produce a hole-bearing skeleton.
* :func:`parse_skeleton` — deterministically split a skeleton into its
  prefix, its named holes, and the recombination tail (the "combinator").

The orchestrator owns rocq-mcp interaction (skeleton verification, per-hole
proving, assembly); this module never touches Coq directly.
"""

from __future__ import annotations

import json
import logging
import re
from dataclasses import dataclass, field, replace
from typing import Any

from core.skill_prompt import (
    BudgetSettings,
    PromptAssembly,
    assemble_system_prompt,
    parse_load_directives,
    strip_load_directives,
)
from core.skill_registry import ExecutionState, SkillRegistry
from core.telemetry import ThreadLocalTelemetry
from storage.idea_store import ProofHole
from tools.llm_client import LLMConfig, chat_completion

log = logging.getLogger(__name__)

__all__ = [
    "Decomposer",
    "TriageDecision",
    "ParsedSkeleton",
    "parse_skeleton",
    "assemble_skeleton_proof",
]


# ---------------------------------------------------------------------------
# Prompt templates
# ---------------------------------------------------------------------------


_TRIAGE_SYSTEM = """你是 CHiP 证明系统的**分诊器** (triage)。给定一条待证定理及其初始
Rocq/Coq 目标，判断它应该走 `"direct"`（直接线性证明）还是 `"decompose"`
（拆成带 admit 洞的形式化骨架）路线。

具体判据由已激活的 `chip-decomposition` skill（§1 triage）提供，请严格按其
判据判断，不要凭空发明标准。

输出格式（严格，只输出一个 ```json 块）
=======================================
```json
{"mode": "direct | decompose", "reason": "一句话依据"}
```
"""


_SKELETON_SYSTEM = """你是 CHiP 证明系统的**分解器** (decomposer)。你的任务：把给定定理拆成一个
**带 admit 洞的形式化证明骨架 (proof skeleton with holes)**，而不是自然语言步骤。

骨架的核心契约（洞的形状与命名、带 admit 可编译、组合尾要求、起手预处理、
领域特定的切法、洞粒度、常见失败与纠正）全部由已激活的 `chip-decomposition`
skill 提供，**必须严格遵守**；本 prompt 只规定输出协议。

必须满足的硬性要求（协议层，编排器会机器检查）:
- 骨架必须**至少含一个** `assert (HchipK : <命题>) by admit.` 形式的命名洞；
- 除 `by admit` 洞之外**禁止**出现任何裸 `admit.` / `Admitted.`；
- 骨架在每个洞都 admit 的情况下必须整体关闭所有目标（接口机器可检查）。

输出格式（严格，只输出一个 ```json 块）
=======================================
```json
{
  "summary": "一句话说明如何切分（按什么结构、切成几个洞）",
  "skeleton": "pre_process.\\nExists <witness>.\\nassert (Hchip1 : <PropA>) by admit.\\nassert (Hchip2 : <PropB>) by admit.\\nentailer!; [exact Hchip1 | exact Hchip2 | lia]."
}
```

`skeleton` 是**单个字符串**，用 `\\n` 分隔每条 tactic 句子。不要输出 `Proof.` /
`Qed.` / `Admitted.`（编排层会补 `Proof.`/`Qed.`）。不要有多余解释文字。
如果你收到"上一次骨架验证失败"的反馈，请针对报错修正（调整洞命题、补齐前缀
预处理、修正组合尾），重新输出完整骨架。
"""


# ---------------------------------------------------------------------------
# Structured outputs
# ---------------------------------------------------------------------------


@dataclass
class TriageDecision:
    mode: str            # "direct" | "decompose"
    reason: str = ""
    raw_response: str = ""


@dataclass
class ParsedSkeleton:
    """Deterministic decomposition of a skeleton string."""

    raw: str
    holes: list[ProofHole] = field(default_factory=list)
    combinator: str = ""
    ok: bool = False
    error: str = ""
    # (start, end) offsets into ``raw`` of each hole's full
    # ``assert (Hk : Pk) by admit.`` sentence, parallel to ``holes``. Used to
    # splice per-hole proofs back into the skeleton during assembly.
    spans: list[tuple[int, int]] = field(default_factory=list)


# ---------------------------------------------------------------------------
# Skeleton parsing (deterministic — no LLM)
# ---------------------------------------------------------------------------


_ADMIT_HOLE_TAIL_RE = re.compile(r"\s*by\s+admit\s*\.", re.I)
_BARE_ADMIT_RE = re.compile(r"\badmit\b|\bAdmitted\b", re.I)


def _match_balanced_paren(text: str, open_idx: int) -> int:
    """Given index of a '(', return index just past the matching ')'.

    Returns -1 if unbalanced. Ignores parens inside Coq string literals.
    """
    depth = 0
    in_str = False
    i = open_idx
    n = len(text)
    while i < n:
        ch = text[i]
        if in_str:
            if ch == '"':
                in_str = False
        elif ch == '"':
            in_str = True
        elif ch == "(":
            depth += 1
        elif ch == ")":
            depth -= 1
            if depth == 0:
                return i + 1
        i += 1
    return -1


def parse_skeleton(skeleton: str) -> ParsedSkeleton:
    """Split a hole-bearing skeleton into holes + recombination tail.

    A hole is any sentence of the exact shape
    ``assert ( NAME : PROP ) by admit .`` (whitespace-insensitive). For each
    hole we record its ``proposition`` and the ``prefix`` — the verbatim
    skeleton text preceding that hole's ``assert`` (so replaying it from
    ``rocq_start`` reproduces the exact local context, with earlier holes
    still ``by admit`` and thus available as hypotheses).

    The parse fails (``ok=False``) when there are no holes, when a hole's
    ``assert`` is malformed, or when any bare ``admit.`` / ``Admitted.``
    remains outside the recognised ``by admit`` holes — all conditions the
    orchestrator feeds back to the decomposer for a retry.
    """
    text = (skeleton or "").strip()
    if not text:
        return ParsedSkeleton(raw=text, ok=False, error="empty skeleton")

    holes: list[ProofHole] = []
    spans: list[tuple[int, int]] = []
    # Text with recognised holes blanked out, to check for stray admits.
    residual_parts: list[str] = []
    cursor = 0
    for m in re.finditer(r"\bassert\b\s*\(", text, re.I):
        open_idx = m.end() - 1
        if open_idx < cursor:
            # Overlaps a previously consumed hole; skip.
            continue
        close_idx = _match_balanced_paren(text, open_idx)
        if close_idx < 0:
            return ParsedSkeleton(
                raw=text,
                ok=False,
                error=f"unbalanced parentheses in assert near offset {open_idx}",
            )
        tail = text[close_idx:]
        tail_m = _ADMIT_HOLE_TAIL_RE.match(tail)
        if not tail_m:
            # An assert that is NOT a hole (e.g. `assert (H:P). { ... }`) —
            # leave it for the residual/admit check; not treated as a hole.
            continue
        inner = text[open_idx + 1 : close_idx - 1]
        colon = _split_name_prop(inner)
        if colon is None:
            return ParsedSkeleton(
                raw=text,
                ok=False,
                error=f"hole assert must be `assert (NAME : PROP) by admit.`; got `({inner.strip()})`",
            )
        name, prop = colon
        prefix = text[:m.start()].strip()
        span_end = close_idx + tail_m.end()
        holes.append(
            ProofHole(name=name, proposition=prop.strip(), prefix=prefix, depth=0)
        )
        spans.append((m.start(), span_end))
        residual_parts.append(text[cursor : m.start()])
        cursor = span_end

    residual_parts.append(text[cursor:])
    combinator = text[cursor:].strip()

    if not holes:
        return ParsedSkeleton(
            raw=text,
            ok=False,
            error="skeleton contains no `assert (H : P) by admit.` holes",
        )

    # Duplicate hole names would make assembly/`exact Hk` ambiguous.
    names = [h.name for h in holes]
    if len(set(names)) != len(names):
        return ParsedSkeleton(
            raw=text, ok=False, error=f"duplicate hole names: {names}"
        )

    residual = "".join(residual_parts)
    if _BARE_ADMIT_RE.search(residual):
        return ParsedSkeleton(
            raw=text,
            ok=False,
            error=(
                "skeleton contains a bare `admit.`/`Admitted.` outside the "
                "recognised `assert (H:P) by admit.` holes; route all real "
                "work through named holes and close the tail with H1..Hn"
            ),
        )
    if not combinator:
        return ParsedSkeleton(
            raw=text,
            ok=False,
            error="skeleton has no combinator tail after the last hole",
        )

    return ParsedSkeleton(
        raw=text, holes=holes, combinator=combinator, ok=True, spans=spans
    )


def assemble_skeleton_proof(
    skeleton: str, hole_proofs: dict[str, list[str]]
) -> str:
    """Splice each hole's focused proof back into the verified skeleton.

    Replaces every ``assert (Hk : Pk) by admit.`` with::

        assert (Hk : Pk).
        { <proof of Pk> }

    so the assembled script closes goal 1 (the hole) with a braced focused
    subproof — mirroring exactly what the skeleton verified with ``by admit``,
    hence correct by construction once every hole has a real proof. Holes
    without a supplied proof keep ``by admit`` (used for partial/salvage
    assembly). Returns the full tactic body (no ``Proof.``/``Qed.``).
    """
    parsed = parse_skeleton(skeleton)
    if not parsed.ok:
        return skeleton
    out = parsed.raw
    # Replace from the last hole backwards so earlier offsets stay valid.
    for hole, (start, end) in reversed(list(zip(parsed.holes, parsed.spans))):
        proof = hole_proofs.get(hole.name)
        if not proof:
            continue  # leave `by admit` for unfilled holes (salvage mode)
        body = "\n".join("  " + ln for ln in proof)
        replacement = (
            f"assert ({hole.name} : {hole.proposition}).\n"
            f"{{\n{body}\n}}"
        )
        out = out[:start] + replacement + out[end:]
    return out.strip()


def _split_name_prop(inner: str) -> tuple[str, str] | None:
    """Split ``H : P`` on the first top-level ``:`` (outside parens/strings)."""
    depth = 0
    in_str = False
    for i, ch in enumerate(inner):
        if in_str:
            if ch == '"':
                in_str = False
            continue
        if ch == '"':
            in_str = True
        elif ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth -= 1
        elif ch == ":" and depth == 0:
            name = inner[:i].strip()
            prop = inner[i + 1 :].strip()
            if not name or not prop:
                return None
            if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*", name):
                return None
            return name, prop
    return None


# ---------------------------------------------------------------------------
# Decomposer agent
# ---------------------------------------------------------------------------


class Decomposer:
    """LLM-backed CHiP decomposer: triage + skeleton proposal."""

    TRIAGE_AGENT = "decompose-triage"
    SKELETON_AGENT = "decompose-skeleton"

    # Thread-local so concurrent CHiP hole workers never mix telemetry.
    last_activated_skills = ThreadLocalTelemetry(())
    last_skipped_skills = ThreadLocalTelemetry(())
    last_load_skill_requests = ThreadLocalTelemetry(())
    last_load_resource_requests = ThreadLocalTelemetry(())
    last_prompt_tokens = ThreadLocalTelemetry(0)
    last_assembly_notes = ThreadLocalTelemetry(())

    def __init__(
        self,
        llm_cfg: LLMConfig,
        *,
        registry: SkillRegistry | None = None,
        budget: BudgetSettings | None = None,
    ) -> None:
        self._llm = llm_cfg
        self._registry = registry
        self._budget = budget or BudgetSettings()

    # ------------------------------------------------------------------
    # Triage
    # ------------------------------------------------------------------

    def triage(
        self,
        *,
        theorem: str,
        statement: str,
        initial_goal: str,
        func: str = "",
        context_blocks: dict[str, str] | None = None,
        already_loaded: set[str] | None = None,
        memory_context: str = "",
    ) -> TriageDecision:
        user = self._render_triage_prompt(
            theorem=theorem,
            statement=statement,
            initial_goal=initial_goal,
            context_blocks=context_blocks or {},
            memory_context=memory_context,
            structural_hint=_describe_structure(initial_goal or statement),
        )
        state = ExecutionState(
            agent=self.TRIAGE_AGENT,
            goal_text=initial_goal,
            statement=statement,
            func=func,
            theorem=theorem,
        )
        system = self._compose_system(
            base=_TRIAGE_SYSTEM, state=state, already_loaded=already_loaded
        )
        messages = [
            {"role": "system", "content": system},
            {"role": "user", "content": user},
        ]
        # Triage is a routing decision; sample it as coldly as the provider
        # allows so identical goals get identical routes across runs. Only
        # override when the config already sends a temperature — some
        # gateways reject the parameter outright (see LLMConfig.temperature).
        llm_cfg = self._llm
        if llm_cfg.temperature is not None:
            llm_cfg = replace(llm_cfg, temperature=0.0)
        resp = chat_completion(messages, llm_cfg)
        parsed = _extract_json_block(strip_load_directives(resp.content or "")) or {}
        mode = str(parsed.get("mode", "")).strip().lower()
        if mode not in ("direct", "decompose"):
            mode = _heuristic_triage(initial_goal or statement)
        return TriageDecision(
            mode=mode,
            reason=str(parsed.get("reason", "")).strip(),
            raw_response=resp.content or "",
        )

    # ------------------------------------------------------------------
    # Skeleton proposal
    # ------------------------------------------------------------------

    def propose_skeleton(
        self,
        *,
        theorem: str,
        statement: str,
        initial_goal: str,
        func: str = "",
        context_blocks: dict[str, str] | None = None,
        feedback: str = "",
        already_loaded: set[str] | None = None,
        force_load: set[str] | None = None,
        extra_resources: list[tuple[str, str]] | None = None,
        memory_context: str = "",
    ) -> tuple[str, str]:
        """Return ``(skeleton_text, summary)``. ``skeleton_text`` may be empty
        if the model produced nothing parseable."""
        user = self._render_skeleton_prompt(
            theorem=theorem,
            statement=statement,
            initial_goal=initial_goal,
            context_blocks=context_blocks or {},
            feedback=feedback,
            memory_context=memory_context,
        )
        state = ExecutionState(
            agent=self.SKELETON_AGENT,
            goal_text=initial_goal,
            statement=statement,
            func=func,
            theorem=theorem,
        )
        system = self._compose_system(
            base=_SKELETON_SYSTEM,
            state=state,
            already_loaded=already_loaded,
            force_load=force_load,
            extra_resources=extra_resources,
        )
        messages = [
            {"role": "system", "content": system},
            {"role": "user", "content": user},
        ]
        resp = chat_completion(messages, self._llm)
        self._record_load_directives(resp.content)
        parsed = _extract_json_block(strip_load_directives(resp.content or "")) or {}
        skeleton = str(parsed.get("skeleton", "") or "").strip()
        summary = str(parsed.get("summary", "") or "").strip()
        return skeleton, summary

    # ------------------------------------------------------------------
    # Skill / prompt plumbing (mirrors IdeaAgent)
    # ------------------------------------------------------------------

    def _compose_system(
        self,
        *,
        base: str,
        state: ExecutionState,
        already_loaded: set[str] | None,
        force_load: set[str] | None = None,
        extra_resources: list[tuple[str, str]] | None = None,
    ) -> str:
        assembly: PromptAssembly = assemble_system_prompt(
            base,
            registry=self._registry,
            state=state,
            already_loaded=already_loaded or (),
            extra_force_load=force_load or (),
            extra_resources=extra_resources or (),
            budget=self._budget,
        )
        self.last_activated_skills = assembly.activated
        self.last_skipped_skills = assembly.skipped_for_budget
        self.last_prompt_tokens = assembly.estimated_tokens
        self.last_assembly_notes = assembly.notes
        self.last_load_skill_requests = ()
        self.last_load_resource_requests = ()
        return assembly.text

    def _record_load_directives(self, content: str | None) -> None:
        directives = parse_load_directives(content or "")
        self.last_load_skill_requests = directives.skills
        self.last_load_resource_requests = directives.resources

    # ------------------------------------------------------------------
    # Prompt rendering
    # ------------------------------------------------------------------

    @staticmethod
    def _render_triage_prompt(
        *,
        theorem: str,
        statement: str,
        initial_goal: str,
        context_blocks: dict[str, str],
        memory_context: str,
        structural_hint: str = "",
    ) -> str:
        parts = [f"## 定理\n`{theorem}`\n"]
        if statement:
            parts.append("### 定理陈述\n```coq\n" + statement.strip() + "\n```")
        if initial_goal and initial_goal.strip() != statement.strip():
            parts.append("### 初始 goal (rocq-mcp)\n```\n" + initial_goal.strip() + "\n```")
        for title, body in context_blocks.items():
            if body:
                parts.append(f"### {title}\n```\n{str(body).strip()}\n```")
        if memory_context:
            parts.append("### 相关 Memory\n" + memory_context.strip())
        if structural_hint:
            parts.append(
                "### 结构信号（确定性统计，供判断参考）\n" + structural_hint
            )
        parts.append("请判断路线并只输出 JSON。")
        return "\n\n".join(parts)

    @staticmethod
    def _render_skeleton_prompt(
        *,
        theorem: str,
        statement: str,
        initial_goal: str,
        context_blocks: dict[str, str],
        feedback: str,
        memory_context: str,
    ) -> str:
        parts = [f"## 定理\n`{theorem}`\n"]
        if statement:
            parts.append("### 定理陈述\n```coq\n" + statement.strip() + "\n```")
        if initial_goal and initial_goal.strip() != statement.strip():
            parts.append("### 初始 goal (rocq-mcp)\n```\n" + initial_goal.strip() + "\n```")
        for title, body in context_blocks.items():
            if body:
                parts.append(f"### {title}\n```\n{str(body).strip()}\n```")
        if memory_context:
            parts.append("### 相关 Memory\n" + memory_context.strip())
        if feedback:
            parts.append(
                "### ⚠️ 上一次骨架验证失败，请据此修正后重新输出完整骨架\n```\n"
                + feedback.strip()
                + "\n```"
            )
        parts.append("请输出带 admit 洞的证明骨架 JSON（只输出一个 ```json 块）。")
        return "\n\n".join(parts)


# ---------------------------------------------------------------------------
# Utilities
# ---------------------------------------------------------------------------


_JSON_FENCE_RE = re.compile(r"```(?:json)?\s*(.*?)```", re.S | re.I)
_THINK_TAG_RE = re.compile(r"</?think[^>]*>", re.I)


def _describe_structure(goal: str) -> str:
    """Deterministic structural evidence shown to the triage LLM.

    Triage is a sampled LLM decision, so run-to-run it can flip between
    "direct" and "decompose" on the same theorem. Surfacing the same
    deterministic counts every run anchors the decision to the goal's actual
    structure instead of the model's mood.
    """
    g = goal or ""
    sep = g.count("**")
    pure = g.count("[|")
    signals = [
        f"- `**` 空间联结数: {sep}",
        f"- `[| ... |]` 纯命题数: {pure}",
        f"- safeExec/bind/choice 精化链: {'有' if any(n in g for n in ('safeExec', 'safe_choice', '_bind')) else '无'}",
        f"- 析取/存在量词 (`\\/` / `EX`): {'有' if ('\\/' in g or 'EX ' in g) else '无'}",
        f"- goal 文本长度: {len(g)} 字符",
        f"- 确定性启发式判定: `{_heuristic_triage(g)}`（仅供参考，最终由你决定）",
    ]
    return "\n".join(signals)


def _heuristic_triage(goal: str) -> str:
    """Fallback triage when the model output is unusable.

    Decompose when the goal shows structural decomposability (multiple ``**``
    spatial conjuncts, ``safeExec``/bind/choice refinement, or a large
    disjunction); otherwise prove directly.
    """
    g = goal or ""
    if g.count("**") >= 2:
        return "decompose"
    for needle in ("safeExec", "safe_choice", "_bind", "EX ", "\\/"):
        if needle in g:
            return "decompose"
    if len(g) > 1200:
        return "decompose"
    return "direct"


def _extract_json_block(text: str) -> dict | None:
    if not text:
        return None
    text = _THINK_TAG_RE.sub("", text).strip()
    candidate = ""
    for m in _JSON_FENCE_RE.finditer(text):
        block = m.group(1).strip()
        start = block.find("{")
        if start >= 0:
            candidate = _slice_balanced(block, start)
            if candidate:
                break
    if not candidate:
        start = text.find("{")
        if start < 0:
            return None
        candidate = _slice_balanced(text, start)
    if not candidate:
        return None
    try:
        return json.loads(candidate)
    except json.JSONDecodeError:
        return None


def _slice_balanced(text: str, start: int) -> str:
    depth = 0
    in_str = False
    esc = False
    for i in range(start, len(text)):
        ch = text[i]
        if in_str:
            if esc:
                esc = False
            elif ch == "\\":
                esc = True
            elif ch == '"':
                in_str = False
            continue
        if ch == '"':
            in_str = True
        elif ch == "{":
            depth += 1
        elif ch == "}":
            depth -= 1
            if depth == 0:
                return text[start : i + 1]
    return ""
