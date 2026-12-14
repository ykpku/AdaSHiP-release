"""The *idea* agent — designs and maintains natural-language proof plans.

Responsibilities
----------------

1. **Plan generation** — given the theorem statement (and any relevant
   context gathered by the orchestrator, e.g. local lemmas / VC kind
   hints), produce a step-by-step proof sketch where every step names
   its expected tactic family and the expected post-state.

2. **Post-step judgment** — after :class:`~agents.prove_agent.ProveAgent`
   executes a tactic and ``rocq-mcp`` returns a new proof state, decide
   whether:

   * the new state matches the expected change — advance;
   * the plan itself was wrong — revise the step or insert a new one;
   * the tactic was wrong — ask prove-agent to retry.

3. **Plan revision** — rewrite steps whose expectations turned out to be
   incorrect, so the persisted markdown always represents a plan that
   *actually works* once the proof is complete.

The agent is LLM-driven but robust against model jitter: all structured
outputs are parsed out of ```` ```json `` fenced blocks, with tolerant
fall-backs so malformed responses cannot break the loop.
"""

from __future__ import annotations

import json
import logging
import re
from dataclasses import dataclass, field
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
from storage.idea_store import ProofIdea, ProofStep
from tools.llm_client import LLMConfig, chat_completion

log = logging.getLogger(__name__)

__all__ = ["IdeaAgent", "IdeaJudgment"]


# ---------------------------------------------------------------------------
# Prompt templates
# ---------------------------------------------------------------------------


_IDEA_SYSTEM = """你是一名擅长 Coq / Rocq 交互式定理证明的**策略规划师** (idea-agent)。
你的任务是：对给定的定理，生成一个**自然语言的分步证明思路**，供另一个
执行者 agent (prove-agent) 逐步翻译成具体 tactic。

核心原则
========
1. **分步、可验证**：每一步必须给出一个清晰可观察的“预期状态变化”，
   例如『引入假设 H 与变量 n』、『目标分裂为两个子目标：s = nil 和
   s = a :: l』、『goal 中的量词被消去，只剩命题合取』。
2. **贴近 Rocq/Coq tactic 风格**：`intros`、`induction`、`destruct`、
   `rewrite`、`simpl`、`apply`、`unfold`、`reflexivity`、`auto`、
   `lia`、`ring`、`eauto`、`firstorder`、分离逻辑 `entailer!`、`Intros`、
   `Exists` 等，但**不要**把整个证明一次写死；只描述每步**意图**。
3. **完整初始规划**：初始思路必须覆盖从当前 theorem 起点到预期收尾的
   整体路线，通常 3-10 步。不要只输出“先尝试一步再观察”的探索式单步计划；
   后续循环会按真实状态逐步细化/修正。
4. **保持证明抽象层级**：如果当前 goal / hypothesis 已经处在项目提供的抽象
   谓词、分离逻辑 entailment、`safeExec`、程序等价/包含关系等层级上，优先使用
   对应的项目 lemma / tactic 在该层级推进。中间子目标应当选择“足够证明当前目标”
   的最弱关系（例如 entailment、program equivalence、safeExec 保持性、分支执行规则），
   不要无故降到逐点语义、函数外延性、命题外延性或手工展开所有组合子的证明路线。
5. **项目特定证明纪律由 skills 提供**：当前仓库的 VC/refinement/safeExec/
   分离逻辑规则不要硬编码在本系统提示里；必须遵守已激活 skill
   （尤其 `vc-refinement-planning` / `vc-refinement-judging` /
   `vc-separation-logic-tactics`）中的 mandatory route、反模式和资源加载策略。
   如果 skill 给出“强制/禁止/必须先做”的路线，优先级高于你自己的探索直觉。
6. **每一步都必须包含**:
   - `description`: 自然语言描述你想要做什么（中文）。
   - `expected_tactic`: 建议的 tactic 家族，示例字符串形式（如
     "induction s.", "intros x H.", "destruct n as [|n']."）。
   - `expected_state_change`: 该 tactic 执行后目标/假设会怎么变化。
   - `rationale`: 为什么这样选（简短）。
   - `key_hints`: 关键/难点提示列表，尤其是不要犯的方向性错误。
   - `related_failures`: 当前步骤应避免的 failure memory id 列表，例如
     `failure://char-array-merge-resource-order`；没有则空列表。
   - `related_lemmas`: 当前步骤可能用到的 lemma memory id 列表，例如
     `lemma://store_char_array_merge`；没有则空列表。
   - `search_query` (**仅当当前步骤是「在 lemma 库中搜索」时填写**): 完整的查询命令字符串，
     精确到结尾的句号。例如 `"Search store_char_array."`、`"Search store_char_array split."`、
     `"Check safeExec_bind."`、`"Print bind_bind_equiv."`。**该字段非空意味着 prove-agent
     这一步只应执行该查询，不应该做其它实质 tactic**；orchestrator 会据此判断 prove-agent
     是否照计划行事。普通推理步骤（`apply` / `Exists` / `entailer!` 等）必须把
     `search_query` 留为空字符串 `""`。

什么时候该填 `search_query`？
- 一轮 step 只规划**一条** `Search` / `Check` / `Print` / `Locate`，关键词从「最稳定的
  predicate 名前缀」开始；结果太多再加一个操作词；无结果就**减词换短**。
- 一旦填了 `search_query`，`expected_tactic` 必须与之**字符串等价**（去除多余空格后相等）。
- 同一个 plan 里允许有多个连续的 search step，但每个 step 只发一条查询。
- 如果当前 step 的目的是「先做 0 成本自动化（`entailer!` / `lia` / 等）」，**不要**把那行
  自动化命令放到 `search_query` 里 —— 自动化不是查询。

输出格式（严格遵守，不要有多余文字）
=====================================
将最终思路放到一个 ```json 代码块里，且仅输出一个 JSON 对象：

```json
{
  "summary": "一两句话概括整体证明骨架",
  "steps": [
    {
      "description": "...",
      "expected_tactic": "...",
      "expected_state_change": "...",
      "rationale": "...",
      "key_hints": ["..."],
      "related_failures": ["failure://..."],
      "related_lemmas": ["lemma://..."],
      "search_query": ""
    }
  ]
}
```

不要输出 `<think>` / `</think>` / analysis 等内部标记。如果无法确定全部细节，
也必须给出 3-5 步高层计划，并在 `key_hints` 里标注需要观察的状态。
"""


_JUDGE_SYSTEM = """你是同一位 idea-agent，现在正在**观察 prove-agent 的执行结果**。
刚刚 prove-agent 针对当前策略步骤执行了一个 tactic，`rocq-mcp` 返回了
新的证明状态。请判断事实与预期的差距，并选择下一步行为。

你必须从以下**四类**判断里挑一个，并将理由与可能的修正放到 JSON 中返回：

1. `"match"`        —— 新状态与 `expected_state_change` 吻合，前进到下一步。
2. `"accept_diff"`  —— tactic 合法且推进了证明，但与预期不完全一致；
                       这表示最初的预期需要被**修订**（更新成实际发生的情况），
                       然后继续前进。请在 `revised_step` 中给出修订后的
                       描述 / expected_state_change。
3. `"revise_idea"`  —— 当前这一步的设想不合适，应**调整策略**后再尝试
                       （同一步重做，但 description/expected_tactic 变了）。
                       请在 `revised_step` 给出新版本。
4. `"retry_tactic"` —— 策略没错，但 prove-agent 给出的 tactic 写法/选择
                       有问题（比如语法错误、名字错、方向错）。让 prove-agent
                       重新生成。可选地在 `hint` 中提示它注意什么。
5. `"request_rollback"` —— **更早的某一步走错了路**，导致后续无论怎么改写
                       当前步都无法推进（典型：之前的 `entailer!` / `pre_process`
                       / `Intros` / `destruct` 把关键前件 / safeExec 假设 / `[| .. |]`
                       纯事实丢失了，当前状态信息已不足以完成证明）。这种情况下
                       **不要**再 `revise_idea` 当前步——请直接判 `request_rollback`，
                       编排层会把证明状态回退到那一步之前并重新规划。请在
                       `reason` 里点明是哪一步、丢失了什么信息。

额外规则
========
- 如果 `proof_finished` 为 true，一律判定为 `"match"`。
- 只有在确实判断「根因在更早步骤、当前步无法自救」时才用 `request_rollback`；
  如果只是当前步策略需要换个写法，仍用 `revise_idea` / `retry_tactic`。
- 如果新状态包含 `error` 字段（说明 tactic 执行失败），必须
  `retry_tactic` 或 `revise_idea`，**不能**判 `match` / `accept_diff`。
  特别是 `State ... expired` / `Use rocq_start to begin a new session`
  这类会话状态过期错误，表示没有得到可靠的新证明状态；即使
  `state_after` 文本显示 `(no goals reported)`，也**绝不能**把它当作证明完成。
- 如果同一步骤已经被你修订 >= 2 次仍然失败，倾向于 `revise_idea`
  并大幅重写这一步。
- 项目特定判定纪律由 skills 提供：safeExec 抽象层、结构性 assert、
  过早 `safeExec_proequiv`、`search_query` 对齐等细则必须遵守
  `vc-refinement-judging` skill。若 skill 中的反模式被触发，不要用
  `accept_diff` 把错误路线继续放大。

输出格式（严格遵守）
====================

```json
{
  "verdict": "match | accept_diff | revise_idea | retry_tactic | request_rollback",
  "reason": "一两句话的判断依据",
  "revised_step": {
      "description": "...",
      "expected_tactic": "...",
      "expected_state_change": "...",
      "rationale": "...",
      "search_query": ""
  },
  "hint": "可选：给 prove-agent 的重试提示"
}
```

`revised_step` 仅在 `accept_diff` 或 `revise_idea` 时是必填的，其它
verdict 下可以省略或置空。
"""


# ---------------------------------------------------------------------------
# Structured output
# ---------------------------------------------------------------------------


VALID_VERDICTS = {
    "match",
    "accept_diff",
    "revise_idea",
    "retry_tactic",
    "request_rollback",
}


@dataclass
class IdeaJudgment:
    """Structured judgment returned by :meth:`IdeaAgent.evaluate`."""

    verdict: str                              # one of VALID_VERDICTS
    reason: str = ""
    revised_step: dict[str, Any] | None = None
    hint: str = ""
    raw_response: str = ""

    @property
    def should_advance(self) -> bool:
        return self.verdict in ("match", "accept_diff")

    @property
    def needs_idea_revision(self) -> bool:
        return self.verdict in ("accept_diff", "revise_idea")

    @property
    def needs_tactic_retry(self) -> bool:
        return self.verdict == "retry_tactic"

    @property
    def requests_rollback(self) -> bool:
        return self.verdict == "request_rollback"


# ---------------------------------------------------------------------------
# IdeaAgent
# ---------------------------------------------------------------------------


class IdeaAgent:
    """LLM-backed planner that also serves as a step-level judge."""

    PLAN_AGENT = "idea-plan"
    JUDGE_AGENT = "idea-judge"

    # Per-call telemetry; the orchestrator reads these right after each public
    # call. Thread-local so concurrent CHiP hole workers never mix telemetry.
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
    # Planning
    # ------------------------------------------------------------------

    def generate_plan(
        self,
        *,
        theorem: str,
        statement: str,
        initial_goal: str = "",
        func: str = "",
        context_blocks: dict[str, str] | None = None,
        existing_idea: ProofIdea | None = None,
        already_loaded: set[str] | None = None,
        force_load: set[str] | None = None,
        extra_resources: list[tuple[str, str]] | None = None,
        memory_context: str = "",
    ) -> ProofIdea:
        """Produce (or refresh) a :class:`ProofIdea` for ``theorem``.

        ``context_blocks`` is a free-form dict of extra background (local
        definitions, candidate lemmas, VC kind etc.) to insert into the
        prompt.  Values are rendered as fenced blocks and should already
        be trimmed to a reasonable size.
        """
        user_prompt = self._render_plan_prompt(
            theorem=theorem,
            statement=statement,
            initial_goal=initial_goal,
            context_blocks=context_blocks or {},
            existing_idea=existing_idea,
            memory_context=memory_context,
        )

        state = ExecutionState(
            agent=self.PLAN_AGENT,
            goal_text=initial_goal,
            statement=statement,
            func=func,
            theorem=theorem,
        )
        system_prompt = self._compose_system(
            base=_IDEA_SYSTEM,
            state=state,
            already_loaded=already_loaded,
            force_load=force_load,
            extra_resources=extra_resources,
        )

        messages = [
            {"role": "system", "content": system_prompt},
            {"role": "user", "content": user_prompt},
        ]

        resp = chat_completion(messages, self._llm)
        self._record_load_directives(resp.content)
        clean_content = _strip_non_json_markup(strip_load_directives(resp.content or ""))
        parsed = _extract_json_block(clean_content) or {}
        steps_raw = parsed.get("steps") or []
        summary = parsed.get("summary", "") or ""

        idea = existing_idea or ProofIdea(theorem=theorem, func=func)
        idea.theorem = theorem
        if func:
            idea.func = func
        idea.goal = initial_goal or idea.goal or statement
        idea.summary = summary or idea.summary
        idea.status = "in_progress"
        idea.attempts += 1
        # replace steps wholesale for a fresh plan
        idea.steps = []
        for i, s in enumerate(steps_raw, start=1):
            if not isinstance(s, dict):
                continue
            idea.add_step(
                description=str(s.get("description", "")).strip(),
                expected_tactic=str(s.get("expected_tactic", "")).strip(),
                expected_state_change=str(s.get("expected_state_change", "")).strip(),
                rationale=str(s.get("rationale", "")).strip(),
                key_hints=_as_str_list(s.get("key_hints")),
                related_failures=_as_memory_refs(s.get("related_failures"), "failure://"),
                related_lemmas=_as_memory_refs(s.get("related_lemmas"), "lemma://"),
                search_query=str(s.get("search_query", "")).strip(),
            )
        if not idea.steps:
            idea.log_note("plan parse failed; using structured fallback plan")
            for s in _fallback_plan_steps(
                theorem=theorem,
                statement=statement,
                initial_goal=initial_goal,
            ):
                idea.add_step(**s)
        idea.log_note(
            f"plan generated ({len(idea.steps)} steps, model={self._llm.model})"
        )
        return idea

    # ------------------------------------------------------------------
    # Judgment
    # ------------------------------------------------------------------

    def evaluate(
        self,
        *,
        idea: ProofIdea,
        step: ProofStep,
        tactic: str,
        state_before_text: str,
        state_after_text: str,
        proof_finished: bool,
        error: str = "",
        retry_count: int = 0,
        revision_count: int = 0,
        recent_tactics: tuple[str, ...] | list[str] = (),
        already_loaded: set[str] | None = None,
        force_load: set[str] | None = None,
        extra_resources: list[tuple[str, str]] | None = None,
        memory_context: str = "",
    ) -> IdeaJudgment:
        """Ask the LLM to compare actual vs. expected state transition."""
        if proof_finished:
            self._reset_telemetry()
            return IdeaJudgment(
                verdict="match",
                reason="proof_finished flag set by rocq-mcp",
            )

        context = self._render_judge_prompt(
            idea=idea,
            step=step,
            tactic=tactic,
            state_before_text=state_before_text,
            state_after_text=state_after_text,
            error=error,
            retry_count=retry_count,
            revision_count=revision_count,
            memory_context=memory_context,
        )
        state = ExecutionState(
            agent=self.JUDGE_AGENT,
            goal_text=state_after_text or state_before_text,
            statement=idea.goal or "",
            step_description=step.description,
            step_expected_tactic=step.expected_tactic,
            step_expected_state_change=step.expected_state_change,
            last_error=error,
            recent_tactics=tuple(recent_tactics),
            retry_count=retry_count,
            revision_count=revision_count,
            func=idea.func,
            theorem=idea.theorem,
        )
        system_prompt = self._compose_system(
            base=_JUDGE_SYSTEM,
            state=state,
            already_loaded=already_loaded,
            force_load=force_load,
            extra_resources=extra_resources,
        )
        messages = [
            {"role": "system", "content": system_prompt},
            {"role": "user", "content": context},
        ]
        resp = chat_completion(messages, self._llm)
        self._record_load_directives(resp.content)
        clean_content = strip_load_directives(resp.content or "")
        parsed = _extract_json_block(clean_content) or {}
        verdict = str(parsed.get("verdict", "")).strip()
        if verdict not in VALID_VERDICTS:
            # Conservative fallback when the model is unclear.
            verdict = "retry_tactic" if error else "match"

        revised = parsed.get("revised_step")
        if revised is not None and not isinstance(revised, dict):
            revised = None

        return IdeaJudgment(
            verdict=verdict,
            reason=str(parsed.get("reason", "")).strip(),
            revised_step=revised,
            hint=str(parsed.get("hint", "")).strip(),
            raw_response=resp.content,
        )

    # ------------------------------------------------------------------
    # Skill / prompt plumbing
    # ------------------------------------------------------------------

    def _compose_system(
        self,
        *,
        base: str,
        state: ExecutionState,
        already_loaded: set[str] | None,
        force_load: set[str] | None,
        extra_resources: list[tuple[str, str]] | None,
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
        # Clear last load directives — populated in _record_load_directives.
        self.last_load_skill_requests = ()
        self.last_load_resource_requests = ()
        return assembly.text

    def _record_load_directives(self, content: str | None) -> None:
        directives = parse_load_directives(content or "")
        self.last_load_skill_requests = directives.skills
        self.last_load_resource_requests = directives.resources

    def _reset_telemetry(self) -> None:
        self.last_activated_skills = ()
        self.last_skipped_skills = ()
        self.last_load_skill_requests = ()
        self.last_load_resource_requests = ()
        self.last_prompt_tokens = 0
        self.last_assembly_notes = ()

    # ------------------------------------------------------------------
    # Apply a judgment to the stored idea
    # ------------------------------------------------------------------

    @staticmethod
    def apply_revision(step: ProofStep, revised: dict[str, Any] | None) -> None:
        if not revised:
            return
        desc = str(revised.get("description", "")).strip()
        exp_tac = str(revised.get("expected_tactic", "")).strip()
        exp_change = str(revised.get("expected_state_change", "")).strip()
        rationale = str(revised.get("rationale", "")).strip()
        if desc:
            step.revise(desc, exp_change)
        if exp_tac:
            step.expected_tactic = exp_tac
        if rationale:
            step.rationale = rationale
        if revised:
            if "key_hints" in revised:
                step.key_hints = _as_str_list(revised.get("key_hints"))
            if "related_failures" in revised:
                step.related_failures = _as_memory_refs(
                    revised.get("related_failures"), "failure://"
                )
            if "related_lemmas" in revised:
                step.related_lemmas = _as_memory_refs(
                    revised.get("related_lemmas"), "lemma://"
                )
            if "search_query" in revised:
                step.search_query = str(
                    revised.get("search_query") or ""
                ).strip()

    # ------------------------------------------------------------------
    # Prompt helpers
    # ------------------------------------------------------------------

    @staticmethod
    def _render_plan_prompt(
        *,
        theorem: str,
        statement: str,
        initial_goal: str,
        context_blocks: dict[str, str],
        existing_idea: ProofIdea | None,
        memory_context: str = "",
    ) -> str:
        parts: list[str] = []
        parts.append(f"## 定理\n`{theorem}`\n")
        if statement:
            parts.append("### 定理陈述\n```coq\n" + statement.strip() + "\n```")
        if initial_goal and initial_goal.strip() != statement.strip():
            parts.append("### 初始 goal (rocq-mcp)\n```\n" + initial_goal.strip() + "\n```")
        for title, body in context_blocks.items():
            if not body:
                continue
            parts.append(f"### {title}\n```\n{body.strip()}\n```")
        if memory_context:
            parts.append("### 相关 Memory（按需召回）\n" + memory_context.strip())
        if existing_idea and existing_idea.steps:
            parts.append(
                "### 既有思路（失败/过时，请重新规划）\n"
                + "\n".join(
                    f"- Step {s.index}: {s.description} (expected: "
                    f"{s.expected_tactic or 'n/a'}; failures: "
                    f"{', '.join(s.related_failures) or 'none'}; lemmas: "
                    f"{', '.join(s.related_lemmas) or 'none'})"
                    for s in existing_idea.steps
                )
            )
        parts.append(
            "请根据上述信息输出分步证明思路 JSON（不要有其他多余文本）。"
        )
        return "\n\n".join(parts)

    @staticmethod
    def _render_judge_prompt(
        *,
        idea: ProofIdea,
        step: ProofStep,
        tactic: str,
        state_before_text: str,
        state_after_text: str,
        error: str,
        retry_count: int,
        revision_count: int,
        memory_context: str = "",
    ) -> str:
        parts: list[str] = [
            f"## 定理: `{idea.theorem}`",
            f"## 当前步骤 (Step {step.index}/{len(idea.steps)})",
            f"- 描述: {step.description}",
            f"- 期望 tactic: `{step.expected_tactic or 'n/a'}`",
            f"- 预期状态变化: {step.expected_state_change or 'n/a'}",
            f"- search_query: `{step.search_query}`" if step.search_query
            else "- search_query: (空 - 该步不应该是信息查询步)",
            f"- 已经在本步骤重试 tactic 次数: {retry_count}",
            f"- 已经在本步骤修订思路次数: {revision_count}",
            f"- 相关 failure memory: {', '.join(step.related_failures) or 'none'}",
            f"- 相关 lemma memory: {', '.join(step.related_lemmas) or 'none'}",
            "",
            "## prove-agent 实际提交的 tactic",
            f"```coq\n{tactic.strip()}\n```",
            "",
            "## 执行前的证明状态",
            f"```\n{state_before_text.strip() or '(n/a)'}\n```",
            "",
            "## 执行后的证明状态",
            f"```\n{state_after_text.strip() or '(n/a)'}\n```",
        ]
        if error:
            parts.append("")
            parts.append("## rocq-mcp 返回的错误")
            parts.append(f"```\n{error.strip()}\n```")
        if memory_context:
            parts.append("")
            parts.append("## 相关 Memory（按需召回）")
            parts.append(memory_context.strip())
        parts.append("")
        parts.append("请输出 JSON 判断结果，只返回一个 ```json 块。")
        return "\n".join(parts)


# ---------------------------------------------------------------------------
# Utilities
# ---------------------------------------------------------------------------


_JSON_FENCE_RE = re.compile(r"```(?:json)?\s*(.*?)```", re.S | re.I)
_THINK_TAG_RE = re.compile(r"</?think[^>]*>", re.I)
_XMLISH_TAG_RE = re.compile(r"</?(?:analysis|final|commentary)[^>]*>", re.I)


def _extract_json_block(text: str) -> dict | None:
    """Extract the first ```json ... ``` block (or a bare JSON object)."""
    if not text:
        return None
    text = _strip_non_json_markup(text)
    candidate = ""
    for m in _JSON_FENCE_RE.finditer(text):
        block = m.group(1).strip()
        start = block.find("{")
        if start >= 0:
            candidate = _slice_balanced(block, start)
            if candidate:
                break
    if not candidate:
        # Fall back: first balanced { ... }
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


def _strip_non_json_markup(text: str) -> str:
    if not text:
        return text
    text = _THINK_TAG_RE.sub("", text)
    text = _XMLISH_TAG_RE.sub("", text)
    return text.strip()


def _fallback_plan_steps(
    *,
    theorem: str,
    statement: str,
    initial_goal: str,
) -> list[dict[str, Any]]:
    """Domain-agnostic fallback used when the model's plan JSON cannot be parsed.

    All project-specific knowledge (which preprocessing tactic opens a VC,
    which templates handle witnesses / branches / resources, which automation
    closes pure side conditions) lives in the always-on planning and proving
    skills that both idea-agent and prove-agent see on every call. This
    fallback therefore only encodes the generic three-phase shape
    (preprocess -> align structure -> close) and defers every concrete tactic
    choice to the skills.
    """
    del theorem, statement, initial_goal  # shape-only fallback; skills decide
    return [
        {
            "description": (
                "按已激活规划 skill 的起手纪律执行本项目的标准预处理 tactic"
                "（不要退化为裸 `intros.` 或手工展开定义），并观察预处理后的"
                "真实证明状态。"
            ),
            "expected_tactic": "",
            "expected_state_change": (
                "目标与前件按项目预处理展开，变量与纯事实进入上下文，"
                "暴露出可分类的目标结构。"
            ),
            "rationale": "计划解析失败时的兜底：具体预处理 tactic 由 skill 提供，此处不做规定。",
            "key_hints": ["严格遵循规划/证明 skill 中「第一步」的约定。"],
            "related_failures": [],
            "related_lemmas": [],
        },
        {
            "description": (
                "根据预处理后的目标结构，在规划 skill 的模板分类索引中选择"
                "对应模板并推进（witness、分支、资源对齐等）。"
            ),
            "expected_tactic": "",
            "expected_state_change": "目标的主结构被消解或拆分，剩余的 side condition 暴露出来。",
            "rationale": "结构推进的具体路线由 skill 模板决定，不在兜底计划里硬编码。",
            "key_hints": ["只使用 skill 明确存在的 tactic，不要猜测不存在的 tactic 或 lemma。"],
            "related_failures": [],
            "related_lemmas": [],
        },
        {
            "description": "对剩余的纯 side condition 按 skill 的自动化 tactic 建议收尾。",
            "expected_tactic": "",
            "expected_state_change": "剩余纯目标被自动化 tactic 关闭，或留下少量可观察子目标供下一轮修订。",
            "rationale": "避免过早搜索 lemma，先尝试 skill 列出的轻量自动化。",
            "key_hints": [],
            "related_failures": [],
            "related_lemmas": [],
        },
    ]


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


def _as_str_list(value: Any) -> list[str]:
    if value is None:
        return []
    if isinstance(value, str):
        return [value.strip()] if value.strip() else []
    if isinstance(value, list):
        return [str(v).strip() for v in value if str(v).strip()]
    return [str(value).strip()] if str(value).strip() else []


def _as_memory_refs(value: Any, prefix: str) -> list[str]:
    refs: list[str] = []
    for item in _as_str_list(value):
        if not item.startswith(prefix):
            continue
        if item not in refs:
            refs.append(item)
    return refs
