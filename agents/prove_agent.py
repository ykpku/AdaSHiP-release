"""The *prove* agent — turns a natural-language step into concrete tactics.

For each plan step produced by :class:`~agents.idea_agent.IdeaAgent`,
:class:`ProveAgent` asks the LLM for a **small** tactic fragment (one
tactic, or a tightly-coupled group) that implements the step, given the
current proof state returned by ``rocq-mcp``.

The output is structured so the orchestrator can always recover a
runnable Coq fragment even if the model adds commentary:

* If the model returns a ```` ```coq `` block, we use that.
* Otherwise we fall back to the first non-empty line that looks like a
  tactic.
* A sentinel ``DONE`` in the body is recognised so the agent can
  explicitly declare the step complete without emitting a tactic.

The prove-agent never persists its own state — everything it needs is
passed in per call.  It's intentionally stateless so the orchestrator
owns the retry budget and history.
"""

from __future__ import annotations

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
from storage.idea_store import ProofStep, ProofIdea
from tools.llm_client import LLMConfig, chat_completion

log = logging.getLogger(__name__)

__all__ = ["ProveAgent", "TacticSuggestion"]


# ---------------------------------------------------------------------------
# Prompt
# ---------------------------------------------------------------------------


_PROVE_SYSTEM = """你是 Coq / Rocq 交互式证明中的 **tactic 执行者** (prove-agent)。
你会从 idea-agent 那里拿到：

* 当前要完成的**单个步骤**（自然语言描述 + 期望 tactic 提示 + 预期状态变化）；
* 刚刚由 `rocq-mcp` 返回的**真实当前证明状态** (goals + hypotheses)；
* 可能的上轮失败信息 / 重试提示。

你的工作是输出**下一步要提交给 rocq-mcp 的 tactic**。注意：

1. **最小粒度**：每次只发一到几条紧密相关的 tactic，不要一次性尝试证完
   整个定理。目标是让 idea-agent 能逐步观察状态变化。
2. **语法合法**：每条 tactic 必须以 `.` 结尾；不要输出 `Proof.` /
   `Qed.` / `Admitted.` / `End` 等会破坏交互会话的命令。
3. **对齐当前 goal**：根据 goal 的实际结构选择 tactic；项目特定的
   tactic 选择策略（预处理、分离逻辑、witness、自动化收尾等）遵循
   已激活 skill 的指导。
4. **谨慎使用强力自动化**：`auto.`、`eauto.`、`firstorder.` 可以尝试，
   但若 goal 明显需要归纳或具体重写，优先用结构化 tactic。
5. **允许声明已完成**：如果当前 goal 显示证明已经结束（没有剩余目标），
   输出单独一行 `DONE`（不要加句点），表示无需再发 tactic。
6. **Memory 不是 Coq 真相**：如果相关 memory 建议使用某个 lemma，而当前
   证明状态/最近查询结果里没有确认该 lemma 的 statement，请先输出
   `Check lemma_name.` / `Search ... .` 这类查询；只有确认后再用具体 tactic。
   不要因为 memory 中出现 lemma 名就猜参数顺序。

输出格式（严格）
================

- 先用一两行 `# 思路:` 中文注释说明你打算怎么推进（可选）；
- 然后把要提交的 tactic 放到一个 ```coq 代码块里，例如:

```coq
intros x H.
induction x as [|n IH].
```

- 或者在无需 tactic 时只输出 `DONE`。
- 不要输出多个 ```coq 块；不要输出 `Proof.` / `Qed.` 等关键字。
"""


_PROVE_RETRY_SYSTEM = """你是 Coq / Rocq 交互式证明中的 **tactic 执行者** (prove-agent)，
现在处于 **retry 模式**：本步骤已经至少失败过一次，prompt 末尾会带有
「本步骤之前的失败尝试」段落。你不是「从零再生成」，而是要做
**诊断 + 最小修正**。

请按以下顺序思考（在 `# 诊断:` 注释里至少回答到第 2 步）:

1. **挑出关键失败**：在 prev_failures 里找最具信息量的那一次（通常是最后
   一次；但如果中间某次报错更具体，引用那一条）。
2. **给出精确原因**：使用已激活 skill 中「Retry 失败诊断分类学」定义的
   类别标签（`unification` / `name_missing` / `direction` /
   `arity_implicit` / `abstraction_layer` / `missing_premise` /
   `wrong_path`），各类别的判定标准与修复路线以 skill 为准。
3. **判断可不可在 tactic 层修复**：可修复类别与对应修复路线见 skill；
   `missing_premise` 与 `wrong_path` 一般**不能**在 tactic 层修复。

通用约束（协议层）
==================

* 同一条 tactic 不要换皮重发；attempt cache 会拒绝 normalize 之后字面相同
  的 tactic。
* 如果上一次错在「lemma 不确定是否存在 / 类型签名不清楚」，先发
  `Search ...` 或 `Check ...` 查询，再做实质 tactic（**不算** 重试浪费）。
* 修正后的 tactic 用与基础 prompt 完全相同的输出格式（一个 ```coq 块）。

不可修复时——升级到 plan 修订
==============================

如果第 3 步判断是 `missing_premise` 或 `wrong_path`，**不要再硬试 tactic**。
请只输出一行升级信号：

```
NEEDS_PLAN_REVISION: <一句话中文原因，说明为何 tactic 层无法修复>
```

约束:

* 升级信号**必须独占一行**，前面只能有可选的 `# 诊断:` 注释；
* 升级信号之后**不要**再给 ```coq 块；
* 升级信号之前**不要**再给 ```coq 块（如果你已经写了，请删掉；orchestrator
  会忽略 tactic 改走 idea-agent 重规划路径）。
* 不要为了「再试一次」而 emit 信号；只在你确信 tactic 写法层修不了时才用。

输出格式（严格）
================

任选其一:

* 修正路径——
  - 可选 `# 诊断: <原因类别 + 一句话>`；
  - 一个 ```coq 块，里面是修正后的 tactic（最小差异，不重写整段）。
* 升级路径——
  - 可选 `# 诊断: <原因类别 + 一句话>`；
  - 一行 `NEEDS_PLAN_REVISION: <中文原因>`。

不要同时给修正块和升级信号；不要输出 `Proof.` / `Qed.` / `Admitted.`；
不要输出 `DONE`（retry 场景下几乎不应该出现，除非你确认上一次报错对应的
goal 已经因为状态推进自然消化）。
"""


def _select_base_system(*, is_retry: bool) -> str:
    """Return the base system prompt depending on whether this call is a retry.

    Kept as a tiny helper (instead of inlining a ternary) so unit tests can
    pin down the selection without spinning up a real LLM call.
    """

    return _PROVE_RETRY_SYSTEM if is_retry else _PROVE_SYSTEM


_NEEDS_PLAN_REVISION_RE = re.compile(
    r"^\s*NEEDS_PLAN_REVISION\s*(?::\s*(?P<reason>.*?))?\s*$",
    re.M,
)
# Fences must sit at the start of a line: an *inline* mention of ``` ```coq ```
# inside a prose sentence (e.g. 「放入一个 ```coq 块即可。」) must never open a
# capture, otherwise the prose between that mention and the real block gets
# parsed as a "tactic" and submitted to rocq-mcp.
_TACTIC_BLOCK_RE = re.compile(
    r"^[ \t]*```(?:coq|rocq)?[ \t]*\r?\n(.*?)^[ \t]*```",
    re.S | re.I | re.M,
)
_THINK_TAG_RE = re.compile(r"</?think[^>]*>", re.I)
_XMLISH_TAG_RE = re.compile(r"</?(?:analysis|final|commentary)[^>]*>", re.I)
_FORBIDDEN_CMDS = (
    r"Proof\b",
    r"Qed\b",
    r"Admitted\b",
    r"Abort\b",
    r"Defined\b",
    r"End\s+M\b",
    r"Reset\b",
    r"Back\b",
    r"Undo\b",
)
_FORBIDDEN_RE = re.compile(r"^\s*(?:" + "|".join(_FORBIDDEN_CMDS) + r")\s*\.", re.I)


# ---------------------------------------------------------------------------
# Structured output
# ---------------------------------------------------------------------------


@dataclass
class TacticSuggestion:
    """A tactic fragment produced by :class:`ProveAgent`."""

    tactic: str                       # body submitted to rocq_check
    is_done: bool = False             # True → step declared finished, skip rocq_check
    commentary: str = ""              # "# 思路:" narration, for logs only
    raw_response: str = ""
    # Set when prove-agent (typically in retry mode) decides the failure cannot
    # be fixed at the tactic level and the orchestrator should escalate to an
    # idea-agent plan revision. ``revision_reason`` carries the model's
    # one-sentence diagnosis to seed the replan prompt.
    needs_plan_revision: bool = False
    revision_reason: str = ""

    @property
    def is_empty(self) -> bool:
        if self.needs_plan_revision:
            # Treat the escalation signal as a deliberate, non-empty response
            # so the orchestrator does not mis-route it to the
            # ``DONE / empty tactic`` rejection branch.
            return False
        return not self.is_done and not self.tactic.strip()


# ---------------------------------------------------------------------------
# ProveAgent
# ---------------------------------------------------------------------------


class ProveAgent:
    """Stateless LLM wrapper that emits the next tactic fragment."""

    AGENT_NAME = "prove"

    # Telemetry — orchestrator inspects after each call. Thread-local so
    # concurrent CHiP hole workers never mix telemetry.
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

    def next_tactic(
        self,
        *,
        idea: ProofIdea,
        step: ProofStep,
        state_text: str,
        previous_failures: list[dict[str, str]] | None = None,
        hint: str = "",
        retry_count: int = 0,
        revision_count: int = 0,
        recent_tactics: tuple[str, ...] | list[str] = (),
        already_loaded: set[str] | None = None,
        force_load: set[str] | None = None,
        extra_resources: list[tuple[str, str]] | None = None,
        memory_context: str = "",
        query_knowledge: list[dict[str, str]] | None = None,
    ) -> TacticSuggestion:
        """Ask the LLM for the next tactic(s) to submit to ``rocq-mcp``.

        ``previous_failures`` is a list of ``{"tactic": ..., "error": ...}``
        entries from earlier attempts at this same step, if any.

        ``query_knowledge`` is a stable, theorem-scoped list of
        ``{"query": ..., "result": ...}`` from earlier *successful* Rocq
        queries. Unlike ``previous_failures`` it survives replans / step
        changes, so a search result keeps informing this and later tactics.
        """
        prompt = self._render_prompt(
            idea=idea,
            step=step,
            state_text=state_text,
            previous_failures=previous_failures or [],
            hint=hint,
            memory_context=memory_context,
            query_knowledge=query_knowledge or [],
        )
        last_error = ""
        if previous_failures:
            last_error = (previous_failures[-1].get("error") or "").strip()
        state = ExecutionState(
            agent=self.AGENT_NAME,
            goal_text=state_text,
            statement=idea.goal or "",
            step_description=step.description,
            step_expected_tactic=step.expected_tactic,
            step_expected_state_change=step.expected_state_change,
            last_error=last_error,
            recent_tactics=tuple(recent_tactics),
            retry_count=retry_count,
            revision_count=revision_count,
            func=idea.func,
            theorem=idea.theorem,
        )
        system_prompt = self._compose_system(
            state=state,
            already_loaded=already_loaded,
            force_load=force_load,
            extra_resources=extra_resources,
            is_retry=bool(previous_failures),
        )
        messages = [
            {"role": "system", "content": system_prompt},
            {"role": "user", "content": prompt},
        ]
        resp = chat_completion(messages, self._llm)
        content = resp.content or ""
        # Capture <load_*> directives BEFORE stripping them, so the
        # orchestrator can react on the next turn.
        directives = parse_load_directives(content)
        self.last_load_skill_requests = directives.skills
        self.last_load_resource_requests = directives.resources
        clean = strip_load_directives(content)
        return self._parse(clean)

    # ------------------------------------------------------------------
    # Skill / prompt plumbing
    # ------------------------------------------------------------------

    def _compose_system(
        self,
        *,
        state: ExecutionState,
        already_loaded: set[str] | None,
        force_load: set[str] | None,
        extra_resources: list[tuple[str, str]] | None,
        is_retry: bool = False,
    ) -> str:
        base_system = _select_base_system(is_retry=is_retry)
        assembly: PromptAssembly = assemble_system_prompt(
            base_system,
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

    # ------------------------------------------------------------------
    # Parsing
    # ------------------------------------------------------------------

    @staticmethod
    def _parse(text: str) -> TacticSuggestion:
        text = _strip_non_coq_markup(text)
        commentary = ""
        for line in text.splitlines():
            stripped = line.strip()
            if stripped.startswith("# "):
                commentary = stripped.lstrip("# ").strip()
                break

        # ``NEEDS_PLAN_REVISION`` escalation sentinel takes precedence over
        # any tactic block / DONE marker the model might also have emitted,
        # because retry-mode instructs the model to either fix the tactic OR
        # escalate, never both. Honouring the escalation prevents a
        # contradictory tactic from being submitted.
        revision = _NEEDS_PLAN_REVISION_RE.search(text)
        if revision is not None:
            reason = (revision.group("reason") or "").strip()
            if not reason:
                # Try to pick up the next non-empty, non-fence line as reason.
                tail = text[revision.end():].splitlines()
                for line in tail:
                    s = line.strip()
                    if not s or s.startswith("```") or s.startswith("#"):
                        continue
                    reason = s
                    break
            return TacticSuggestion(
                tactic="",
                is_done=False,
                commentary=commentary,
                raw_response=text,
                needs_plan_revision=True,
                revision_reason=reason,
            )

        # Explicit completion sentinel.
        for line in text.splitlines():
            if line.strip() == "DONE":
                return TacticSuggestion(
                    tactic="",
                    is_done=True,
                    commentary=commentary,
                    raw_response=text,
                )

        m = _TACTIC_BLOCK_RE.search(text)
        body = m.group(1).strip() if m else ""
        if not body:
            # Fallback: first non-comment / non-fence line that ends with `.`
            for line in text.splitlines():
                s = line.strip()
                if not s or s.startswith("#") or s.startswith("```"):
                    continue
                if s == "DONE":
                    continue
                body = s
                break

        body_before_forbidden = _strip_non_coq_markup(body)
        body = _strip_forbidden(body_before_forbidden)
        if body_before_forbidden.strip() and not body.strip():
            # The model produced *only* session-breaking commands (Undo /
            # Restart / Qed / ...). Retrying the same step cannot help — the
            # plan itself demands a forbidden meta-command, so escalate to an
            # idea-agent plan revision instead of looping on empty tactics.
            return TacticSuggestion(
                tactic="",
                is_done=False,
                commentary=commentary,
                raw_response=text,
                needs_plan_revision=True,
                revision_reason=(
                    "prove-agent 输出的 tactic 只包含框架禁止的会话级命令"
                    f"（{_clip_line(body_before_forbidden)}）。rocq-mcp 采用"
                    "状态回溯而非 Undo/Restart，请重规划该步骤，改用从已有"
                    "state 继续的普通 tactic 路线。"
                ),
            )
        if body and not _looks_runnable(body):
            # Prose (e.g. a stray Chinese sentence captured from commentary)
            # must never be submitted to rocq-mcp as a tactic.
            body = ""
        return TacticSuggestion(
            tactic=body,
            is_done=False,
            commentary=commentary,
            raw_response=text,
        )

    # ------------------------------------------------------------------
    # Prompt rendering
    # ------------------------------------------------------------------

    @staticmethod
    def _render_prompt(
        *,
        idea: ProofIdea,
        step: ProofStep,
        state_text: str,
        previous_failures: list[dict[str, str]],
        hint: str,
        memory_context: str = "",
        query_knowledge: list[dict[str, str]] | None = None,
    ) -> str:
        parts: list[str] = [
            f"## 定理: `{idea.theorem}`",
            "",
            "## 整体思路",
            idea.summary or "(idea-agent 未提供 summary)",
            "",
            f"## 当前步骤 (Step {step.index}/{len(idea.steps)})",
            f"- 描述: {step.description}",
            f"- 期望 tactic 提示: `{step.expected_tactic or 'n/a'}`",
            f"- 预期状态变化: {step.expected_state_change or 'n/a'}",
            f"- search_query: `{step.search_query}`" if step.search_query
            else "- search_query: (空 - 该步不是信息查询步)",
        ]
        if step.search_query:
            parts.extend(
                [
                    "",
                    "## 强制查询步骤",
                    "当前 step 的 `search_query` 非空，因此本轮只允许执行这条查询命令，",
                    "不要输出任何证明 tactic、rewrite/assert/prog_nf/lia，也不要改写查询。",
                    "请原样输出一个 ```coq 代码块，内容必须是：",
                    "```coq",
                    step.search_query.strip(),
                    "```",
                ]
            )
        if step.rationale:
            parts.append(f"- 理由: {step.rationale}")
        if step.key_hints:
            parts.append("- 关键提示:")
            parts.extend(f"  - {h}" for h in step.key_hints)
        if step.related_failures:
            parts.append(
                "- 相关 failure memory: " + ", ".join(step.related_failures)
            )
        if step.related_lemmas:
            parts.append(
                "- 相关 lemma memory: " + ", ".join(step.related_lemmas)
            )

        parts.extend(
            [
                "",
                "## 当前证明状态 (from rocq-mcp)",
                "```",
                state_text.strip() or "(no goals info)",
                "```",
            ]
        )

        if query_knowledge:
            parts.append("")
            parts.append(
                "## 已确认的查询结果（稳定上下文，跨步骤/重规划保留）"
            )
            parts.append(
                "下面是之前 `Search`/`Print`/`Check`/`About`/`Locate` 已经返回过的真实结果。"
                "请**直接基于这些结果**选择下一步 tactic（例如使用其中确认存在的 lemma/定义），"
                "不要重复发起同样的查询。"
            )
            for i, q in enumerate(query_knowledge, 1):
                qy = (q.get("query") or "").strip()
                res = (q.get("result") or "").strip()
                if not res:
                    continue
                if len(res) > 4000:
                    res = res[:4000] + f"\n... (truncated, {len(res)} chars total)"
                parts.append(f"{i}. `{qy}`")
                parts.append(f"```text\n{res}\n```")

        if previous_failures:
            parts.append("")
            parts.append("## 本步骤之前的失败尝试（请勿重复同样写法）")
            for i, f in enumerate(previous_failures[-5:], 1):
                kind = f.get("kind") or "tactic"
                label = "query" if kind in {"query", "query_result"} else "tactic"
                attempt_text = f.get("query") or f.get("tactic") or ""
                parts.append(f"{i}. {label}: `{attempt_text}`")
                err = (f.get("error") or "").strip()
                if err:
                    max_chars = 12000 if kind == "query_result" else 1200
                    if len(err) > max_chars:
                        err = err[:max_chars] + (
                            f"\n... (truncated, {len(err)} chars total)"
                        )
                    parts.append(f"   result/error:\n```text\n{err}\n```")

        if hint:
            parts.append("")
            parts.append(f"## idea-agent 给出的重试提示\n{hint.strip()}")

        if memory_context:
            parts.append("")
            parts.append("## 相关 Memory（按需召回）")
            parts.append(memory_context.strip())

        parts.append("")
        parts.append(
            "请给出下一步要提交给 rocq-mcp 的 tactic（遵循系统提示中的输出格式）。"
        )
        return "\n".join(parts)


# ---------------------------------------------------------------------------
# Helpers
# ---------------------------------------------------------------------------


_FOCUS_TOKEN_RE = re.compile(r"^(?:[{}]|-+|\++|\*+)$")


def _looks_runnable(body: str) -> bool:
    """Heuristic gate: could ``body`` contain at least one Rocq sentence?

    rocq-mcp splits on ASCII ``.`` terminators (plus bare focus/bullet
    tokens). Text without any of those — typically prose accidentally
    captured from the model's commentary, e.g. ``块即可。`` with a CJK full
    stop — would be silently split into *zero* commands and must be
    rejected here instead of being submitted.
    """
    for line in body.splitlines():
        s = line.strip()
        if not s or s.startswith("(*"):
            continue
        if _FOCUS_TOKEN_RE.match(s):
            return True
        if "." in s:
            return True
    return False


def _clip_line(text: str, limit: int = 120) -> str:
    flat = " ".join(text.split())
    return flat if len(flat) <= limit else flat[: limit - 3] + "..."


def _strip_forbidden(body: str) -> str:
    """Remove lines that include forbidden session-breaking commands."""
    if not body:
        return body
    cleaned: list[str] = []
    for line in body.splitlines():
        if _FORBIDDEN_RE.search(line):
            continue
        cleaned.append(line)
    return "\n".join(cleaned).strip()


def _strip_non_coq_markup(text: str) -> str:
    """Remove model-internal tags that must never reach Rocq."""
    if not text:
        return text
    text = _THINK_TAG_RE.sub("", text)
    text = _XMLISH_TAG_RE.sub("", text)
    return text.strip()
