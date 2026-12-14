"""Regression tests for the relaxed ``_ADMITTED_LEMMA_RE``.

The extractor must accept every statement shape that can be left
``Admitted.`` in QCP-style manual proof files:

* VC witness lemmas   ``Lemma proof_of_X : X.``   (short name = ``X``)
* full-proposition helpers, with either keyword and arbitrary statements
  (``Theorem cons_eq : forall ...``, binders before the colon, multi-line
  statements) — short name falls back to the full name.
"""

from tools.proof_tools import extract_admitted_targets


def test_vc_witness_lemma_keeps_goal_short_name():
    text = (
        "Lemma proof_of_foo_return_wit_1 : foo_return_wit_1.\n"
        "Proof.\nAdmitted.\n"
    )
    assert extract_admitted_targets(text) == [
        ("proof_of_foo_return_wit_1", "foo_return_wit_1")
    ]


def test_theorem_full_proposition_is_a_target():
    text = (
        "Theorem cons_eq : forall [A : Type] (a1 a2: A) (l1 l2: list A),\n"
        "  a2 :: l2 = a1 :: l1 -> a2 = a1 /\\ l2 = l1 .\n"
        "Proof.\nAdmitted.\n"
    )
    assert extract_admitted_targets(text) == [("cons_eq", "cons_eq")]


def test_lemma_with_binders_before_colon_is_a_target():
    text = (
        "Lemma free_exclude_i_split (sg: StableGlobVars) (l : list TaskID) "
        "(tID : TaskID) :\n"
        "  P sg l tID.\n"
        "Proof.\nAdmitted.\n"
    )
    assert extract_admitted_targets(text) == [
        ("free_exclude_i_split", "free_exclude_i_split")
    ]


def test_multiline_statement_without_space_before_colon():
    text = (
        "Lemma testbit_land2:\n"
        "forall x p,0<=p->Z.testbit x p=false<->Z.land x (Z.shiftl 1 p) = 0.\n"
        "Proof.\nAdmitted.\n"
    )
    assert extract_admitted_targets(text) == [
        ("testbit_land2", "testbit_land2")
    ]


def test_qed_blocks_are_not_targets_and_do_not_leak_across_boundaries():
    text = (
        "Lemma proved_one : foo_wit_1.\n"
        "Proof.\nauto.\nQed.\n\n"
        "Lemma pending_one : foo_wit_2.\n"
        "Proof.\nAdmitted.\n"
    )
    assert extract_admitted_targets(text) == [("pending_one", "foo_wit_2")]


def test_definition_boundary_stops_the_match():
    text = (
        "Lemma proved : foo_wit_1.\n"
        "Proof.\nauto.\nQed.\n\n"
        "Definition helper := 1.\n\n"
        "Admitted_comment_free_zone := 0.\n"
    )
    assert extract_admitted_targets(text) == []
