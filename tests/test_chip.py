"""Tests for CHiP — Contract-checked Hierarchical Proving.

Covers the deterministic pieces (skeleton parsing / assembly, data-model
round-trip, heuristic triage) and an end-to-end happy-path run of the
orchestrator's CHiP loop against fully faked rocq-mcp / agents (no network,
no Coq).
"""

from __future__ import annotations

from pathlib import Path

import pytest

from agents.decomposer import (
    TriageDecision,
    assemble_skeleton_proof,
    parse_skeleton,
    _heuristic_triage,
)
from agents.idea_agent import IdeaJudgment
from agents.orchestrator import Orchestrator
from agents.prove_agent import TacticSuggestion
from mcp_client.rocq_client import ProofState
from storage.idea_store import IdeaStore, ProofHole, ProofIdea


# ---------------------------------------------------------------------------
# parse_skeleton
# ---------------------------------------------------------------------------


def test_parse_skeleton_extracts_holes_prefix_and_combinator():
    sk = (
        "pre_process.\n"
        "Exists g lvs.\n"
        "assert (H1 : store_uint_array p 4 l) by admit.\n"
        "assert (H2 : safeExec s (atomic x) Q) by admit.\n"
        "entailer!; [exact H1 | exact H2 | lia]."
    )
    ps = parse_skeleton(sk)
    assert ps.ok, ps.error
    assert [h.name for h in ps.holes] == ["H1", "H2"]
    assert ps.holes[0].proposition == "store_uint_array p 4 l"
    assert ps.holes[1].proposition == "safeExec s (atomic x) Q"
    # H1's prefix is everything before its assert.
    assert ps.holes[0].prefix == "pre_process.\nExists g lvs."
    # H2's prefix must include H1 (still `by admit`) so it is in context.
    assert "assert (H1 : store_uint_array p 4 l) by admit." in ps.holes[1].prefix
    assert ps.combinator == "entailer!; [exact H1 | exact H2 | lia]."
    assert len(ps.spans) == 2


def test_parse_skeleton_handles_nested_parens_in_proposition():
    sk = "pre_process.\nassert (H1 : f (a : nat) (b : nat) = g (x)) by admit.\nexact H1."
    ps = parse_skeleton(sk)
    assert ps.ok
    assert ps.holes[0].proposition == "f (a : nat) (b : nat) = g (x)"


def test_parse_skeleton_rejects_no_holes():
    ps = parse_skeleton("pre_process. entailer!.")
    assert not ps.ok
    assert "no" in ps.error.lower()


def test_parse_skeleton_rejects_bare_admit_outside_holes():
    ps = parse_skeleton("pre_process.\nassert (H1 : P) by admit.\nadmit.")
    assert not ps.ok
    assert "admit" in ps.error.lower()


def test_parse_skeleton_rejects_duplicate_hole_names():
    sk = (
        "pre_process.\n"
        "assert (H1 : P) by admit.\n"
        "assert (H1 : Q) by admit.\n"
        "exact H1."
    )
    ps = parse_skeleton(sk)
    assert not ps.ok
    assert "duplicate" in ps.error.lower()


def test_parse_skeleton_requires_combinator_tail():
    ps = parse_skeleton("pre_process.\nassert (H1 : P) by admit.")
    assert not ps.ok


# ---------------------------------------------------------------------------
# assemble_skeleton_proof
# ---------------------------------------------------------------------------


def test_assemble_full_proof_splices_braced_subproofs():
    sk = (
        "pre_process.\n"
        "assert (H1 : P1) by admit.\n"
        "assert (H2 : P2) by admit.\n"
        "entailer!; [exact H1 | exact H2]."
    )
    out = assemble_skeleton_proof(
        sk, {"H1": ["unfold foo.", "entailer!."], "H2": ["auto."]}
    )
    assert "assert (H1 : P1)." in out
    assert "by admit" not in out.split("assert (H2")[0]  # H1 filled
    assert "{\n  unfold foo.\n  entailer!.\n}" in out
    assert "assert (H2 : P2)." in out
    assert out.strip().endswith("entailer!; [exact H1 | exact H2].")


def test_assemble_partial_keeps_admit_for_unfilled_holes():
    sk = (
        "pre_process.\n"
        "assert (H1 : P1) by admit.\n"
        "assert (H2 : P2) by admit.\n"
        "exact H1."
    )
    out = assemble_skeleton_proof(sk, {"H1": ["entailer!."]})
    assert "assert (H1 : P1)." in out           # filled
    assert "assert (H2 : P2) by admit." in out   # left admitted (salvage)


# ---------------------------------------------------------------------------
# data-model round-trip
# ---------------------------------------------------------------------------


def test_proofidea_chip_roundtrip_and_hole_progress():
    idea = ProofIdea(theorem="proof_of_foo", func="foo")
    idea.mode = "chip"
    idea.skeleton = "pre_process.\nassert (H1 : P1) by admit.\nexact H1."
    idea.combinator = "exact H1."
    h1 = ProofHole(
        name="H1", proposition="P1", prefix="pre_process.",
        status="completed", proof_tactics=["lia."],
    )
    h1.subholes = [
        ProofHole(name="H1a", proposition="Pa", status="completed"),
        ProofHole(name="H1b", proposition="Pb", status="pending"),
    ]
    idea.holes = [h1, ProofHole(name="H2", proposition="P2", status="pending")]

    back = ProofIdea.from_markdown(idea.to_markdown())
    assert back.mode == "chip"
    assert back.skeleton == idea.skeleton
    assert [h.name for h in back.holes] == ["H1", "H2"]
    assert back.holes[0].proof_tactics == ["lia."]
    assert len(back.holes[0].subholes) == 2
    assert back.holes[0].subholes[1].status == "pending"
    # H1 is proved directly, so its abandoned subholes count as done (2/2);
    # H2 is a pending leaf (0/1) => (2, 3)
    assert back.hole_progress() == (2, 3)

    back.holes[0].status = "pending"
    # An unproved H1 counts by its subholes (1/2) => (1, 3)
    assert back.hole_progress() == (1, 3)


# ---------------------------------------------------------------------------
# heuristic triage
# ---------------------------------------------------------------------------


def test_heuristic_triage_decomposes_structured_goals():
    assert _heuristic_triage("P ** Q ** R |-- EX x, A ** B") == "decompose"
    assert _heuristic_triage("safeExec s prog Q") == "decompose"
    assert _heuristic_triage("n <= 10 /\\ m > 0") == "direct"


# ---------------------------------------------------------------------------
# End-to-end CHiP flow with fakes
# ---------------------------------------------------------------------------


def _mk_state(state_id, goals="", finished=False, **raw):
    return ProofState(
        state_id=state_id, goals=goals, proof_finished=finished, raw=raw
    )


_G1 = "H : ctx\n|- main goal"
_G2 = "Goal 1:\nP1\n\nGoal 2:\nmain goal"


class _FakeClient:
    """Scripted rocq-mcp client keyed on tactic-body shape.

    Distinguishes: full skeleton verify (has admit + combinator) → all goals
    closed but NOT Qed-able (realistic: every `by admit.` becomes a given-up
    goal, so petanque never reports proof_finished for a holed skeleton);
    prefix replay (has admit, no combinator) → 1 goal; assert-open (single
    `assert (H : P).`) → 2 goals; assembled full proof (braces) → finished;
    hole-closing tactic → back to 1 goal (== target).
    """

    def __init__(self):
        self.checks = []

    # Context-manager protocol so instances double as per-worker hole
    # clients created by ``Orchestrator._new_hole_client``.
    def __enter__(self):
        return self

    def __exit__(self, exc_type, exc, tb):
        return None

    def rocq_start(self, *, file="", theorem="", **_kw):
        return _mk_state(1, goals=_G1)

    def rocq_check(self, body, *, from_state=None, **_kw):
        self.checks.append(body)
        b = body.strip()
        has_admit = "admit" in b
        is_full = ("{" in b) or ("exact H" in b) or ("entailer!;" in b)
        if has_admit and is_full:
            # skeleton (holes admitted): visible goals closed, proof not
            # finishable — exactly what real rocq-mcp/petanque returns.
            return _mk_state(
                10, goals="No goals remaining.", finished=False, given_up_goals=2
            )
        if has_admit:
            return _mk_state(11, goals=_G1)           # prefix replay
        if b.startswith("assert (") and "\n" not in b and b.endswith(")."):
            return _mk_state(12, goals=_G2)           # open hole → 2 goals
        if is_full:
            return _mk_state(13, finished=True)        # assembled full proof
        return _mk_state(14, goals=_G1)                # closing tactic → target


class _FakeDecomposer:
    def __init__(self, skeleton):
        self._skeleton = skeleton

    def triage(self, **_kw):
        return TriageDecision(mode="decompose", reason="fake")

    def propose_skeleton(self, **_kw):
        return self._skeleton, "fake summary"


class _FakeIdeaAgent:
    """Minimal planner/judge standing in for the full-system hole prover."""

    PLAN_AGENT = "idea-plan"
    JUDGE_AGENT = "idea-judge"

    last_activated_skills = ()
    last_skipped_skills = ()
    last_load_skill_requests = ()
    last_load_resource_requests = ()
    last_prompt_tokens = 0
    last_assembly_notes = ()

    def generate_plan(self, *, theorem, statement, initial_goal="", func="",
                      existing_idea=None, **_kw):
        idea = existing_idea or ProofIdea(theorem=theorem, func=func)
        idea.theorem = theorem
        if func:
            idea.func = func
        idea.goal = initial_goal or statement
        idea.status = "in_progress"
        idea.attempts += 1
        idea.steps = []
        idea.add_step(
            description="close the current goal",
            expected_tactic="entailer!.",
            expected_state_change="goal closed",
        )
        return idea

    def evaluate(self, **_kw):
        return IdeaJudgment(verdict="match", reason="fake ok")


class _FakeProveAgent:
    AGENT_NAME = "prove"

    last_activated_skills = ()
    last_skipped_skills = ()
    last_load_skill_requests = ()
    last_load_resource_requests = ()
    last_prompt_tokens = 0
    last_assembly_notes = ()

    def next_tactic(self, **_kw):
        return TacticSuggestion(tactic="entailer!.")


class _StubPipeline:
    project = None


def _make_orchestrator(tmp_path, skeleton, **chip_overrides):
    store = IdeaStore(str(tmp_path / "ideas"))
    chip_config = {
        "enabled": True,
        "max_skeleton_attempts": 2,
        "max_depth": 0,
        "hole_max_steps": 5,
        "hole_max_retries": 3,
        "hole_max_revisions": 1,
        "full_prover_holes": True,
        "parallel_holes": False,
        "plan_holes": False,
        "persist_holes": False,
    }
    chip_config.update(chip_overrides)
    orch = Orchestrator(
        idea_agent=_FakeIdeaAgent(),
        prove_agent=_FakeProveAgent(),
        pipeline=_StubPipeline(),
        idea_store=store,
        rocq_config={},
        eval_config={"theorem_timeout": 0},
        memory_manager=None,
        decomposer=_FakeDecomposer(skeleton),
        chip_config=chip_config,
        hole_client_factory=lambda: _FakeClient(),
    )
    return orch, store


def test_chip_end_to_end_happy_path(tmp_path):
    skeleton = (
        "pre_process.\n"
        "assert (H1 : P1) by admit.\n"
        "assert (H2 : P2) by admit.\n"
        "entailer!; [exact H1 | exact H2]."
    )
    manual = tmp_path / "foo_proof_manual.v"
    manual.write_text(
        "Lemma proof_of_foo : Foo.\nProof.\nAdmitted.\n", encoding="utf-8"
    )
    orch, store = _make_orchestrator(tmp_path, skeleton)
    client = _FakeClient()

    outcome = orch._prove_theorem(
        client=client,
        manual_path=manual,
        func="foo",
        theorem="proof_of_foo",
        context={"short_by_full": {}},
    )

    assert outcome.status == "completed", outcome.error
    assert outcome.tactics, "expected assembled tactics"
    # Assembled proof must contain both filled holes, no remaining admit.
    joined = "\n".join(outcome.tactics)
    assert "assert (H1 : P1)." in joined
    assert "assert (H2 : P2)." in joined
    assert "admit" not in joined

    idea = store.load("foo", "proof_of_foo")
    assert idea is not None
    assert idea.mode == "chip"
    assert idea.status == "completed"
    assert idea.hole_progress() == (2, 2)
    assert all(h.completed for h in idea.holes)
    # Holes must be solved by the full proving system, not the legacy loop.
    assert all("full prover system" in h.notes for h in idea.holes)
    # Each hole's sub-proof is persisted as its own idea file.
    assert store.load("foo", "proof_of_foo::H1") is not None
    assert store.load("foo", "proof_of_foo::H2") is not None


def test_chip_parallel_holes_solve_concurrently(tmp_path):
    """parallel_holes=true solves independent holes on worker threads."""
    skeleton = (
        "pre_process.\n"
        "assert (H1 : P1) by admit.\n"
        "assert (H2 : P2) by admit.\n"
        "entailer!; [exact H1 | exact H2]."
    )
    manual = tmp_path / "foo_proof_manual.v"
    manual.write_text(
        "Lemma proof_of_foo : Foo.\nProof.\nAdmitted.\n", encoding="utf-8"
    )
    orch, store = _make_orchestrator(
        tmp_path, skeleton, parallel_holes=True, hole_workers=2
    )

    outcome = orch._prove_theorem(
        client=_FakeClient(),
        manual_path=manual,
        func="foo",
        theorem="proof_of_foo",
        context={"short_by_full": {}},
    )

    assert outcome.status == "completed", outcome.error
    idea = store.load("foo", "proof_of_foo")
    assert idea.hole_progress() == (2, 2)
    assert all(h.completed for h in idea.holes)
    joined = "\n".join(outcome.tactics)
    assert "admit" not in joined


def test_chip_focused_loop_fallback(tmp_path):
    """full_prover_holes=false restores the legacy focused hole loop."""
    skeleton = (
        "pre_process.\n"
        "assert (H1 : P1) by admit.\n"
        "assert (H2 : P2) by admit.\n"
        "entailer!; [exact H1 | exact H2]."
    )
    manual = tmp_path / "foo_proof_manual.v"
    manual.write_text(
        "Lemma proof_of_foo : Foo.\nProof.\nAdmitted.\n", encoding="utf-8"
    )
    orch, store = _make_orchestrator(tmp_path, skeleton, full_prover_holes=False)

    outcome = orch._prove_theorem(
        client=_FakeClient(),
        manual_path=manual,
        func="foo",
        theorem="proof_of_foo",
        context={"short_by_full": {}},
    )

    assert outcome.status == "completed", outcome.error
    idea = store.load("foo", "proof_of_foo")
    assert all("focused loop" in h.notes for h in idea.holes)


# ---------------------------------------------------------------------------
# _verify_skeleton: admitted holes accepted, strict final assembly
# ---------------------------------------------------------------------------


class _OneStateClient:
    """Client whose rocq_check always returns one scripted state."""

    def __init__(self, state):
        self._state = state

    def rocq_start(self, *, file="", theorem="", **_kw):
        return _mk_state(1, goals=_G1)

    def rocq_check(self, body, *, from_state=None, **_kw):
        return self._state


def _verify(tmp_path, state, **kw):
    orch, _ = _make_orchestrator(tmp_path, "unused")
    manual = tmp_path / "m.v"
    manual.write_text("Lemma t : True.\nAdmitted.\n", encoding="utf-8")
    return orch._verify_skeleton(
        client=_OneStateClient(state), manual_path=manual,
        theorem="t", skeleton="pre_process.\nassert (Hchip1 : P) by admit.\nexact Hchip1.",
        **kw,
    )


def test_verify_skeleton_accepts_given_up_holes(tmp_path):
    # Realistic post-skeleton state: no visible goals, not Qed-able, the
    # admits recorded as given-up goals. Must count as a verified interface.
    st = _mk_state(2, goals="No goals remaining.", finished=False, given_up_goals=1)
    ok, err = _verify(tmp_path, st)
    assert ok, err


def test_verify_skeleton_strict_mode_rejects_hidden_admit(tmp_path):
    # Same state during final assembly (allow_admitted=False) = a hole's
    # proof still contains `admit` → must fail with a clear reason.
    st = _mk_state(2, goals="No goals remaining.", finished=False, given_up_goals=1)
    ok, err = _verify(tmp_path, st, allow_admitted=False)
    assert not ok
    assert "admit" in err.lower()


def test_verify_skeleton_strict_mode_accepts_finished_proof(tmp_path):
    st = _mk_state(2, goals="", finished=True)
    ok, err = _verify(tmp_path, st, allow_admitted=False)
    assert ok, err


def test_verify_skeleton_rejects_shelved_goals(tmp_path):
    st = _mk_state(2, goals="No goals remaining.", finished=False, shelved_goals=1)
    ok, err = _verify(tmp_path, st)
    assert not ok
    assert "shelved" in err.lower()


def test_verify_skeleton_still_rejects_open_goals(tmp_path):
    st = _mk_state(2, goals=_G2, finished=False)
    ok, err = _verify(tmp_path, st)
    assert not ok
    assert "did not close" in err


def test_chip_salvage_persists_partial_progress(tmp_path):
    """When one hole can't be closed, completed holes are still persisted."""
    skeleton = (
        "pre_process.\n"
        "assert (H1 : P1) by admit.\n"
        "assert (H2 : P2) by admit.\n"
        "entailer!; [exact H1 | exact H2]."
    )
    manual = tmp_path / "foo_proof_manual.v"
    manual.write_text(
        "Lemma proof_of_foo : Foo.\nProof.\nAdmitted.\n", encoding="utf-8"
    )
    orch, store = _make_orchestrator(tmp_path, skeleton)

    # A client whose hole-closing tactic never reduces the goal count, so the
    # focused loop for every hole exhausts its budget and fails.
    class _StuckClient(_FakeClient):
        def rocq_check(self, body, *, from_state=None, **_kw):
            b = body.strip()
            has_admit = "admit" in b
            is_full = ("{" in b) or ("exact H" in b) or ("entailer!;" in b)
            if has_admit and is_full:
                return _mk_state(
                    10, goals="No goals remaining.", finished=False,
                    given_up_goals=2,
                )
            if has_admit:
                return _mk_state(11, goals=_G1)
            if b.startswith("assert (") and "\n" not in b and b.endswith(")."):
                return _mk_state(12, goals=_G2)
            if b == "pre_process.":
                return _mk_state(11, goals=_G1)  # prefix replay → 1 goal
            # closing tactic keeps 2 goals → hole never closes
            return _mk_state(14, goals=_G2)

    outcome = orch._prove_theorem(
        client=_StuckClient(),
        manual_path=manual,
        func="foo",
        theorem="proof_of_foo",
        context={"short_by_full": {}},
    )
    assert outcome.status == "failed"
    idea = store.load("foo", "proof_of_foo")
    assert idea.mode == "chip"
    # Skeleton verified (interfaces machine-checked) even though holes failed.
    assert idea.skeleton
    assert idea.hole_progress() == (0, 2)


@pytest.mark.parametrize(
    "body, expected",
    [
        ("assert (H : P).\n{\nreflexivity.\n}", "assert (H : P).\n{\nreflexivity.\n}\nall: idtac."),
        ("{ lia. }  (* done *)\n", "{ lia. }  (* done *)\nall: idtac."),
        ("{ lia. }\nauto.", "{ lia. }\nauto."),
        ("lia. (* } *)", "lia. (* } *)"),
    ],
)
def test_rocq_check_seals_trailing_brace(body, expected):
    from mcp_client.rocq_client import RocqMCPClient

    sent = {}

    class _Capture(RocqMCPClient):
        def __init__(self):
            pass

        def call_tool(self, name, arguments=None, **kw):
            sent.update(arguments)
            raise RuntimeError("stop")

    with pytest.raises(RuntimeError):
        _Capture().rocq_check(body, from_state=1)
    assert sent["body"] == expected


if __name__ == "__main__":
    raise SystemExit(pytest.main([__file__, "-q"]))
