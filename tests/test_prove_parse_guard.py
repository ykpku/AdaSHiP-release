"""Regression tests for prove-agent response parsing hardening.

Covers the real-world failure where an *inline* mention of ``` ```coq ```
inside a prose sentence (「…放入一个规范的 ```coq 块即可。」) opened a regex
capture that swallowed the prose up to the real fenced block, so the string
``块即可。`` was submitted to rocq-mcp as a "tactic".  rocq-mcp then split it
into zero commands (the CJK full stop is not a sentence terminator), echoed
the base state back as a success, and a CHiP hole was judged complete.
"""

from __future__ import annotations

from agents.prove_agent import ProveAgent, _looks_runnable


# The exact raw response that triggered the bug (LOS_TaskCreate wit_5_pure
# Hchip3, attempt 9).
_INLINE_FENCE_RESPONSE = (
    "# 诊断: 前 5 次失败均为「响应未解析出可执行 tactic」（空输出），不是 "
    "tactic 本身报错；只需按计划把 `lia.` 放入一个规范的 ```coq 块即可。\n"
    "\n"
    "```coq\n"
    "lia.\n"
    "```"
)


def test_inline_fence_mention_does_not_open_a_capture():
    suggestion = ProveAgent._parse(_INLINE_FENCE_RESPONSE)

    assert suggestion.tactic == "lia."
    assert "块即可" not in suggestion.tactic


def test_prose_without_ascii_dot_is_rejected_as_empty():
    # No line-anchored fence at all: the fallback line-scan must not accept
    # prose whose only "terminator" is a CJK full stop.
    suggestion = ProveAgent._parse("块即可。")

    assert suggestion.tactic == ""
    assert suggestion.is_empty is True


def test_prose_only_block_is_rejected_as_empty():
    suggestion = ProveAgent._parse(
        "# 思路: 说明性回复\n"
        "```coq\n"
        "先展开定义再收尾即可\n"
        "```\n"
    )

    assert suggestion.tactic == ""
    assert suggestion.is_empty is True


def test_forbidden_only_block_escalates_to_plan_revision():
    # The plan demanded ``Undo.`` (a session-breaking command this framework
    # forbids). Previously the parser silently stripped it to an empty
    # tactic, burning the whole retry budget on "did not parse" errors.
    suggestion = ProveAgent._parse(
        "# 诊断: 按计划撤销 assert\n"
        "```coq\n"
        "Undo.\n"
        "```\n"
    )

    assert suggestion.tactic == ""
    assert suggestion.needs_plan_revision is True
    assert "Undo" in suggestion.revision_reason
    assert suggestion.is_empty is False


def test_mixed_block_keeps_the_non_forbidden_tail():
    suggestion = ProveAgent._parse(
        "```coq\n"
        "Undo.\n"
        "intros; lia.\n"
        "```\n"
    )

    assert suggestion.needs_plan_revision is False
    assert suggestion.tactic == "intros; lia."


def test_looks_runnable_accepts_focus_tokens_and_sentences():
    assert _looks_runnable("intros.") is True
    assert _looks_runnable("-") is True
    assert _looks_runnable("{") is True
    assert _looks_runnable("块即可。") is False
    assert _looks_runnable("先展开定义再收尾即可") is False
