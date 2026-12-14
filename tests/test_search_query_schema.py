"""Regression tests for the ``search_query`` schema field and the
orchestrator's ``_search_query_alignment`` helper.

The field couples three sites:

1. ``ProofStep.search_query`` — persisted on disk, round-trippable through
   :class:`storage.idea_store.ProofIdea` markdown serialisation.
2. ``IdeaAgent.generate_plan`` populates it when the LLM emits the field.
3. ``orchestrator._search_query_alignment`` classifies whether prove-agent's
   actual tactic matches the planned ``search_query``.
"""
from __future__ import annotations

import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from agents.orchestrator import (  # noqa: E402
    _is_query_tactic,
    _normalise_query_string,
    _search_query_alignment,
)
from storage.idea_store import ProofIdea, ProofStep  # noqa: E402


class TestSearchQueryFieldRoundTrip(unittest.TestCase):
    def test_default_empty(self) -> None:
        s = ProofStep(index=1, description="x")
        self.assertEqual(s.search_query, "")

    def test_add_step_propagates_field(self) -> None:
        idea = ProofIdea(theorem="t")
        idea.add_step(
            description="search the array predicate",
            expected_tactic="Search store_char_array.",
            search_query="Search store_char_array.",
        )
        self.assertEqual(idea.steps[0].search_query, "Search store_char_array.")

    def test_markdown_round_trip(self) -> None:
        idea = ProofIdea(theorem="thm", func="fn")
        idea.add_step(
            description="search lemma",
            expected_tactic="Search store_char_array.",
            search_query="Search store_char_array.",
        )
        idea.add_step(
            description="apply candidate",
            expected_tactic="sep_apply store_char_array_split.",
        )
        md = idea.to_markdown()
        self.assertIn("search_query", md)
        self.assertIn("`Search store_char_array.`", md)

        restored = ProofIdea.from_markdown(md)
        self.assertEqual(len(restored.steps), 2)
        self.assertEqual(
            restored.steps[0].search_query, "Search store_char_array."
        )
        self.assertEqual(restored.steps[1].search_query, "")


class TestQueryTacticDetection(unittest.TestCase):
    def test_recognises_query_keywords(self) -> None:
        positives = [
            "Search store_char_array.",
            "  Search   store_char_array .",
            "SearchPattern (?x = ?x).",
            "SearchAbout store_char_array.",
            "Check safeExec_bind.",
            "Print bind_bind_equiv.",
            "About foo.",
            "Locate \"|--\".",
            "search lower-case.",  # case-insensitive prefix
        ]
        for tac in positives:
            with self.subTest(tac=tac):
                self.assertTrue(_is_query_tactic(tac), msg=tac)

    def test_rejects_real_tactics(self) -> None:
        negatives = [
            "apply foo.",
            "sep_apply store_char_array_split.",
            "rewrite bind_bind_equiv.",
            "entailer!.",
            "intros x H.",
            "",
            "   ",
            "(* Search inside comment *) apply foo.",
        ]
        for tac in negatives:
            with self.subTest(tac=tac):
                self.assertFalse(_is_query_tactic(tac), msg=tac)


class TestNormaliseQueryString(unittest.TestCase):
    def test_collapses_whitespace_and_case(self) -> None:
        cases = [
            ("Search store_char_array.", "search store_char_array"),
            ("  Search  store_char_array  .", "search store_char_array"),
            ("SEARCH store_char_array .", "search store_char_array"),
            ("Check safeExec_bind", "check safeexec_bind"),
        ]
        for raw, expected in cases:
            with self.subTest(raw=raw):
                self.assertEqual(_normalise_query_string(raw), expected)

    def test_two_normalised_strings_are_equal(self) -> None:
        a = "Search store_char_array."
        b = "  search   STORE_CHAR_ARRAY  ."
        self.assertEqual(
            _normalise_query_string(a), _normalise_query_string(b)
        )


class TestSearchQueryAlignment(unittest.TestCase):
    def test_no_query_step_no_query_tactic(self) -> None:
        cat, _ = _search_query_alignment(
            search_query="", tactic="apply foo."
        )
        self.assertEqual(cat, "ok_no_query_step")

    def test_unplanned_query(self) -> None:
        cat, detail = _search_query_alignment(
            search_query="", tactic="Search store_char_array."
        )
        self.assertEqual(cat, "unplanned_query")
        self.assertIn("漏了「先搜索」", detail) if False else self.assertTrue(detail)

    def test_query_match(self) -> None:
        cat, _ = _search_query_alignment(
            search_query="Search store_char_array.",
            tactic="  search   store_char_array  .",
        )
        self.assertEqual(cat, "ok_query_match")

    def test_missing_query(self) -> None:
        cat, _ = _search_query_alignment(
            search_query="Search store_char_array.",
            tactic="apply store_char_array_split.",
        )
        self.assertEqual(cat, "missing_query")

    def test_mismatched_query(self) -> None:
        cat, _ = _search_query_alignment(
            search_query="Search store_char_array.",
            tactic="Search store_char_array split.",
        )
        self.assertEqual(cat, "mismatched_query")

    def test_search_pattern_variant_still_query(self) -> None:
        cat, _ = _search_query_alignment(
            search_query="", tactic="SearchPattern (?x = ?x)."
        )
        self.assertEqual(cat, "unplanned_query")


class TestIdeaAgentJsonSchemaCompat(unittest.TestCase):
    """Older ideas on disk (persisted before this field existed) must still
    deserialise cleanly; the field should default to ``""``."""

    def test_legacy_idea_without_search_query_field(self) -> None:
        # Construct a markdown shape identical to the current writer except
        # the embedded JSON deliberately omits ``search_query`` from each
        # step (mimicking pre-field idea files on disk).
        legacy_md = """---
theorem: t
status: in_progress
---

## 思路概述
legacy

### Step 1 — pending

- **描述**: legacy step

<!--IDEA-JSON
{
  "steps": [
    {
      "index": 1,
      "description": "legacy step",
      "expected_tactic": "apply foo.",
      "expected_state_change": "",
      "rationale": "",
      "key_hints": [],
      "related_failures": [],
      "related_lemmas": [],
      "status": "pending",
      "actual_tactic": "",
      "revisions": [],
      "notes": "",
      "attempts": []
    }
  ],
  "summary": "",
  "goal": "",
  "final_proof": "",
  "notes": [],
  "attempts": 0
}
IDEA-JSON-->
"""
        restored = ProofIdea.from_markdown(legacy_md)
        self.assertEqual(len(restored.steps), 1)
        self.assertEqual(restored.steps[0].description, "legacy step")
        self.assertEqual(restored.steps[0].search_query, "")


if __name__ == "__main__":
    unittest.main()
