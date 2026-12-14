from __future__ import annotations

from agents.orchestrator import (
    _AttemptCache,
    _duplicate_attempt_message,
    _extract_coqc_theorem,
    _locate_failing_theorem,
    _proof_state_ambiguous_no_goals,
    _proof_state_effectively_finished,
    _reset_theorem_to_admitted,
    _sanitize_completed_tactics,
    _substitute_admitted,
    _tactic_lines,
)
from agents.idea_agent import _extract_json_block, _fallback_plan_steps
from agents.prove_agent import ProveAgent
from mcp_client.rocq_client import ProofState
from storage.idea_store import ProofIdea, ProofStep


def test_no_goals_without_raw_finished_is_ambiguous_not_complete():
    state = ProofState(state_id=1, goals="", proof_finished=False)

    assert state.goal_count == 0
    assert not _proof_state_effectively_finished(state)
    assert _proof_state_ambiguous_no_goals(state)


def test_state_expired_no_goals_is_error_not_complete():
    state = ProofState(
        state_id=None,
        goals="",
        proof_finished=False,
        raw={
            "error": (
                "State 34 expired (evicted from table or lost to pet restart). "
                "Use rocq_start to begin a new session."
            )
        },
    )

    assert state.goal_count == 0
    assert not _proof_state_effectively_finished(state)
    assert not _proof_state_ambiguous_no_goals(state)


def test_raw_proof_finished_with_error_is_not_authoritative():
    state = ProofState(
        state_id=None,
        goals="",
        proof_finished=True,
        raw={"error": "State 34 expired"},
    )

    assert not _proof_state_effectively_finished(state)


def test_raw_proof_finished_is_authoritative():
    state = ProofState(state_id=1, goals="", proof_finished=True)

    assert _proof_state_effectively_finished(state)
    assert not _proof_state_ambiguous_no_goals(state)


def test_extract_coqc_theorem_from_incomplete_proof_error():
    err = "File \"x.v\", line 3, characters 0-4:\nError:  (in proof proof_of_f): Attempt to save an incomplete proof"

    assert _extract_coqc_theorem(err) == "proof_of_f"


def test_locate_failing_theorem_falls_back_to_error_line():
    text = (
        "Require Import Foo.\n"
        "\n"
        "Lemma strategy1_correctness : strategy1.\n"
        "Proof.\n"
        "entailer!.\n"
        "Qed.\n"
        "\n"
        "Lemma strategy2_correctness : strategy2.\n"
        "Proof.\n"
        "subst.\n"
        "entailer!.\n"
        "subst. entailer!.\n"
        "Qed.\n"
    )
    # ``No such goal.`` errors carry no ``(in proof X)`` marker, only a line.
    err = 'File "./x.v", line 12, characters 0-6:\nError: No such goal.'

    assert _locate_failing_theorem(err, text) == "strategy2_correctness"


def test_locate_failing_theorem_prefers_in_proof_marker():
    err = (
        'File "x.v", line 3, characters 0-4:\n'
        "Error:  (in proof proof_of_f): Attempt to save an incomplete proof"
    )

    assert _locate_failing_theorem(err, "Lemma other : True.\n") == "proof_of_f"


def test_reset_theorem_to_admitted_replaces_whole_body():
    # Corrupted shape actually produced in the wild: a leaked ``Admitted.``
    # inside the script followed by an orphan ``Qed.``.
    text = (
        "Lemma proof_of_a : True.\n"
        "Proof.\n"
        "entailer!.\n"
        "admit.\n"
        "admit. Admitted.\n"
        "Qed.\n"
        "\n"
        "Lemma proof_of_b : True.\n"
        "Proof.\n"
        "exact I.\n"
        "Qed.\n"
    )

    new_text, changed = _reset_theorem_to_admitted(text, "proof_of_a")

    assert changed
    assert "Lemma proof_of_a : True.\nAdmitted." in new_text
    assert "entailer!" not in new_text.split("proof_of_b")[0]
    # The following theorem is untouched.
    assert "Lemma proof_of_b : True.\nProof.\nexact I.\nQed." in new_text


def test_reset_theorem_to_admitted_is_stable_on_already_admitted():
    text = "Lemma proof_of_a : True.\nAdmitted.\n"

    _, changed = _reset_theorem_to_admitted(text, "proof_of_a")

    assert not changed


def test_tactic_lines_split_combined_sentences_and_filter_terminators():
    lines = _tactic_lines(["Proof.", "subst.", "entailer!.", "admit. Admitted."])

    assert lines == ["subst.", "entailer!.", "admit."]


def test_tactic_lines_keep_qualified_names_and_strings_intact():
    lines = _tactic_lines(
        ['rewrite (proj2 (Z.eqb_neq p 0) Hp).', 'unfold f. simpl.']
    )

    assert lines == [
        "rewrite (proj2 (Z.eqb_neq p 0) Hp).",
        "unfold f.",
        "simpl.",
    ]


def test_sanitize_dedups_combined_line_repeating_multiline_tail():
    # rocq-mcp recorded the tail sentence-by-sentence, then the final accepted
    # block repeated it packed on a single line.
    tactics = [
        "pre_process_default.",
        "entailer!.",
        "subst.",
        "entailer!.",
        "subst. entailer!.",
    ]

    assert _sanitize_completed_tactics(tactics) == [
        "pre_process_default.",
        "entailer!.",
        "subst.",
        "entailer!.",
    ]


def test_sanitize_keeps_legitimate_single_repeated_sentence():
    tactics = ["destruct H.", "entailer!; congruence.", "entailer!; congruence."]

    assert _sanitize_completed_tactics(tactics) == tactics


def test_substitute_admitted_writes_admitted_for_admit_scripts():
    text = "Lemma proof_of_a : True.\nAdmitted.\n"

    new_text, changed = _substitute_admitted(
        text, "proof_of_a", ["entailer!.", "admit."]
    )

    assert changed
    assert "Admitted." in new_text
    assert "Qed." not in new_text


def test_substitute_admitted_writes_qed_for_clean_scripts():
    text = "Lemma proof_of_a : True.\nAdmitted.\n"

    new_text, changed = _substitute_admitted(text, "proof_of_a", ["exact I."])

    assert changed
    assert "Proof.\nexact I.\nQed." in new_text
    assert "Admitted." not in new_text


def test_attempt_cache_blocks_duplicate_query_with_cached_result():
    step = ProofStep(
        index=1,
        description="lookup lemma",
        attempts=[
            {
                "kind": "query",
                "status": "ok",
                "query": "Check store_char_array_tail_merge.",
                "result": "store_char_array_tail_merge : forall ...",
            }
        ],
    )
    cache = _AttemptCache(step)

    hit = cache.get(kind="query", text="Check   store_char_array_tail_merge.")

    assert hit is not None
    assert hit.status == "ok"
    assert "store_char_array_tail_merge" in _duplicate_attempt_message(hit)


def test_attempt_cache_normalises_duplicate_tactic_whitespace():
    step = ProofStep(
        index=1,
        description="merge",
        attempts=[
            {
                "kind": "tactic",
                "status": "checked",
                "tactic": "sep_apply store_char_array_tail_merge; [lia | idtac].",
                "error": "Cannot find witness",
                "verdict": "retry_tactic",
            }
        ],
    )
    cache = _AttemptCache(step)

    hit = cache.get(
        kind="tactic",
        text="sep_apply   store_char_array_tail_merge; [lia | idtac].",
    )

    assert hit is not None
    assert hit.verdict == "retry_tactic"


def test_prove_parser_strips_think_tags_from_tactic_block():
    suggestion = ProveAgent._parse(
        "<think># 思路: unfold first\n"
        "```coq\n"
        "unfold LOS_CurrNanosec_safety_wit_1; intros.</think>\n"
        "```\n"
    )

    assert suggestion.tactic == "unfold LOS_CurrNanosec_safety_wit_1; intros."
    assert "</think>" not in suggestion.tactic


def test_prove_parser_strips_think_tags_from_fallback_line():
    suggestion = ProveAgent._parse("</think>\n\nintros.")

    assert suggestion.tactic == "intros."


def test_prove_prompt_includes_search_query_as_forced_query_step():
    idea = ProofIdea(theorem="T", func="f", summary="summary")
    step = ProofStep(
        index=1,
        description="search for choice/test lemmas",
        expected_tactic="Search choice test.",
        expected_state_change="proof state unchanged",
        search_query="Search choice test.",
    )
    idea.steps = [step]

    prompt = ProveAgent._render_prompt(
        idea=idea,
        step=step,
        state_text="|- goal",
        previous_failures=[],
        hint="",
    )

    assert "- search_query: `Search choice test.`" in prompt
    assert "## 强制查询步骤" in prompt
    assert "Search choice test." in prompt
    assert "不要输出任何证明 tactic" in prompt


def test_prove_prompt_renders_query_result_history_text():
    idea = ProofIdea(theorem="T", func="f", summary="summary")
    step = ProofStep(index=1, description="use search result")
    idea.steps = [step]

    prompt = ProveAgent._render_prompt(
        idea=idea,
        step=step,
        state_text="|- goal",
        previous_failures=[
            {
                "kind": "query_result",
                "query": "Search choice (_ == _).",
                "error": "$ Search choice (_ == _).\nchoice_r_equiv : ...",
            }
        ],
        hint="",
    )

    assert "1. query: `Search choice (_ == _).`" in prompt
    assert "choice_r_equiv" in prompt


def test_idea_json_parser_handles_nested_steps_in_fence_with_think_tags():
    parsed = _extract_json_block(
        "<think>draft</think>\n```json\n"
        "{\n"
        '  "summary": "plan",\n'
        '  "steps": [\n'
        '    {"description": "a", "expected_tactic": "pre_process.", "key_hints": []},\n'
        '    {"description": "b", "expected_tactic": "lia.", "key_hints": ["x"]}\n'
        "  ]\n"
        "}\n"
        "```"
    )

    assert parsed is not None
    assert len(parsed["steps"]) == 2
    assert parsed["steps"][1]["key_hints"] == ["x"]


def test_fallback_plan_is_domain_agnostic_and_defers_to_skills():
    steps = _fallback_plan_steps(
        theorem="proof_of_LOS_CurrNanosec_return_wit_1",
        statement=(
            "Lemma proof_of_LOS_CurrNanosec_return_wit_1 : "
            "LOS_CurrNanosec_return_wit_1."
        ),
        initial_goal="|-LOS_CurrNanosec_return_wit_1",
    )

    assert len(steps) >= 3
    # The fallback must not degrade into a bare `intros.` opener and must not
    # hardcode any concrete project tactic — the skills own that knowledge.
    assert steps[0]["expected_tactic"] != "intros."
    assert "预处理" in steps[0]["description"]
    combined = " ".join(
        s["description"] + " " + s["expected_tactic"] for s in steps
    )
    # `split_pure_spatial` does not exist in this project (the prove skill
    # explicitly forbids it); the old hardcoded fallback used to suggest it.
    assert "split_pure_spatial" not in combined

