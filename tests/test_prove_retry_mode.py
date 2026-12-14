"""Unit tests for prove-agent retry-mode prompt and ``NEEDS_PLAN_REVISION`` sentinel.

These tests focus on three small but load-bearing pieces:

1. ``_select_base_system`` swaps between :data:`_PROVE_SYSTEM` and
   :data:`_PROVE_RETRY_SYSTEM` based on the ``is_retry`` flag — the
   orchestrator drives that flag from ``previous_failures``.
2. ``ProveAgent._parse`` recognises the ``NEEDS_PLAN_REVISION`` line as an
   escalation sentinel, takes precedence over any tactic block / DONE
   marker, and pulls the model's diagnosis into ``revision_reason``.
3. ``TacticSuggestion.is_empty`` does **not** classify an escalation as
   empty — otherwise the orchestrator would reroute the signal into the
   "DONE / empty tactic" rejection path.
"""

from __future__ import annotations

from agents.prove_agent import (
    ProveAgent,
    TacticSuggestion,
    _PROVE_RETRY_SYSTEM,
    _PROVE_SYSTEM,
    _select_base_system,
)


# ---------------------------------------------------------------------------
# _select_base_system
# ---------------------------------------------------------------------------


def test_select_base_system_returns_default_when_not_retry():
    assert _select_base_system(is_retry=False) is _PROVE_SYSTEM


def test_select_base_system_returns_retry_prompt_when_retry():
    assert _select_base_system(is_retry=True) is _PROVE_RETRY_SYSTEM


def test_retry_prompt_mentions_diagnosis_and_escalation_sentinel():
    # Sanity-check: the retry prompt actually instructs the model to do
    # diagnosis-then-fix and, when needed, to emit the escalation sentinel.
    body = _PROVE_RETRY_SYSTEM
    assert "诊断" in body
    assert "NEEDS_PLAN_REVISION" in body
    assert "retry" in body.lower()


# ---------------------------------------------------------------------------
# _parse — escalation sentinel
# ---------------------------------------------------------------------------


def test_parse_recognises_needs_plan_revision_with_inline_reason():
    response = (
        "# 诊断: missing_premise — 找不到通用 safe_step lemma\n"
        "NEEDS_PLAN_REVISION: 项目里没有通用 safe_step 引理，从零 assert 必失败\n"
    )
    suggestion = ProveAgent._parse(response)

    assert suggestion.needs_plan_revision is True
    assert suggestion.tactic == ""
    assert suggestion.is_done is False
    assert "safe_step" in suggestion.revision_reason
    assert suggestion.is_empty is False


def test_parse_recognises_needs_plan_revision_without_inline_reason():
    response = (
        "# 诊断: wrong_path\n"
        "NEEDS_PLAN_REVISION\n"
        "思路本身不对，应该改用 in-H 反向消去而不是再 assert 新子目标。\n"
    )
    suggestion = ProveAgent._parse(response)

    assert suggestion.needs_plan_revision is True
    assert suggestion.tactic == ""
    assert "in-H 反向消去" in suggestion.revision_reason


def test_parse_escalation_overrides_accidental_tactic_block():
    """If the model contradicts itself by emitting both, escalation wins.

    Retry-mode instructs the model to pick exactly one of (tactic block,
    escalation sentinel). When it accidentally produces both, honouring the
    escalation prevents a tactic that the model itself flagged as wrong
    from reaching ``rocq_check``.
    """
    response = (
        "```coq\n"
        "eapply safeExec_bind. (* 我自己也知道这条不对 *)\n"
        "```\n"
        "NEEDS_PLAN_REVISION: eapply safeExec_bind 是消去方向，单独用作目标必失败\n"
    )
    suggestion = ProveAgent._parse(response)

    assert suggestion.needs_plan_revision is True
    assert suggestion.tactic == ""
    assert suggestion.is_done is False
    # The contradictory tactic block must NOT make it through.
    assert "eapply safeExec_bind" not in suggestion.tactic


def test_parse_without_sentinel_still_returns_normal_suggestion():
    response = (
        "# 思路: 先 unfold wrapper\n"
        "```coq\n"
        "unfold LOS_UDelay; intros.\n"
        "```\n"
    )
    suggestion = ProveAgent._parse(response)

    assert suggestion.needs_plan_revision is False
    assert suggestion.revision_reason == ""
    assert suggestion.tactic == "unfold LOS_UDelay; intros."


def test_parse_done_marker_still_works_when_no_escalation():
    suggestion = ProveAgent._parse("DONE\n")

    assert suggestion.needs_plan_revision is False
    assert suggestion.is_done is True
    assert suggestion.tactic == ""


# ---------------------------------------------------------------------------
# TacticSuggestion.is_empty
# ---------------------------------------------------------------------------


def test_is_empty_false_for_plan_revision_escalation():
    suggestion = TacticSuggestion(
        tactic="",
        needs_plan_revision=True,
        revision_reason="missing core lemma",
    )

    assert suggestion.is_empty is False


def test_is_empty_true_for_blank_tactic_without_done_or_escalation():
    suggestion = TacticSuggestion(tactic="")

    assert suggestion.is_empty is True


def test_is_empty_false_for_done_marker():
    suggestion = TacticSuggestion(tactic="", is_done=True)

    assert suggestion.is_empty is False
