"""Unit tests for ``core.skill_registry`` — trigger semantics + conflict detection.

Covers:

* skill-name conflict detection (pitfall: name collisions)
* per-agent listings (skills not declared for the agent never match)
* every trigger type with both a positive and a negative case
  (pitfall: trigger pollution)
* priority ordering
"""
from __future__ import annotations

import shutil
import sys
import tempfile
import textwrap
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from core.skill_loader import parse_skill_md  # noqa: E402
from core.skill_registry import (  # noqa: E402
    ExecutionState,
    SkillConflictError,
    SkillRegistry,
)


def _make_skill(
    tmp: Path,
    *,
    rel: str,
    body: str = "BODY",
    frontmatter: str,
) -> Path:
    p = tmp / rel / "SKILL.md"
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text(
        textwrap.dedent(f"---\n{frontmatter}\n---\n") + body + "\n",
        encoding="utf-8",
    )
    return p


class TestRegistry(unittest.TestCase):
    def setUp(self) -> None:
        self.tmp = Path(tempfile.mkdtemp(prefix="skill_registry_"))

    def tearDown(self) -> None:
        shutil.rmtree(self.tmp, ignore_errors=True)

    # ---- conflict detection -------------------------------------------

    def test_duplicate_name_raises(self) -> None:
        _make_skill(
            self.tmp,
            rel="a",
            frontmatter=(
                "name: shared\n"
                "description: x\n"
                "triggers:\n  - type: always\n    priority: 1\n"
            ),
        )
        _make_skill(
            self.tmp,
            rel="b",
            frontmatter=(
                "name: shared\n"
                "description: y\n"
                "triggers:\n  - type: always\n    priority: 1\n"
            ),
        )
        with self.assertRaises(SkillConflictError):
            SkillRegistry.from_dirs([self.tmp])

    # ---- per-agent listings -------------------------------------------

    def test_agent_filter(self) -> None:
        _make_skill(
            self.tmp,
            rel="prove-only",
            frontmatter=(
                "name: prove-only\ndescription: x\n"
                "agents: [prove]\n"
                "triggers:\n  - type: always\n    priority: 1\n"
            ),
        )
        reg = SkillRegistry.from_dirs([self.tmp])
        self.assertEqual([s.name for s in reg.for_agent("prove")], ["prove-only"])
        self.assertEqual(reg.for_agent("idea-plan"), [])

    # ---- trigger types: positive & negative ---------------------------

    def _registry_with(self, **trigger_yaml: str) -> SkillRegistry:
        rel = trigger_yaml.pop("rel", "x")
        triggers = trigger_yaml["triggers"]
        _make_skill(
            self.tmp,
            rel=rel,
            frontmatter=(
                "name: x\ndescription: y\n"
                "agents: [prove]\n"
                f"{triggers}"
            ),
        )
        return SkillRegistry.from_dirs([self.tmp])

    def test_goal_pattern(self) -> None:
        reg = self._registry_with(
            triggers="triggers:\n  - type: goal_pattern\n    pattern: '\\\\|--'\n"
                     "    priority: 5\n"
        )
        on = ExecutionState(agent="prove", goal_text="P |-- Q")
        off = ExecutionState(agent="prove", goal_text="forall x, x = x")
        self.assertEqual(len(reg.match(on)), 1)
        self.assertEqual(reg.match(off), [])

    def test_error_pattern(self) -> None:
        reg = self._registry_with(
            triggers="triggers:\n  - type: error_pattern\n    pattern: 'Cannot find'\n"
                     "    priority: 5\n"
        )
        on = ExecutionState(agent="prove", last_error="Cannot find foo")
        off = ExecutionState(agent="prove", last_error="some other err")
        self.assertEqual(len(reg.match(on)), 1)
        self.assertEqual(reg.match(off), [])

    def test_step_keyword(self) -> None:
        reg = self._registry_with(
            triggers="triggers:\n  - type: step_keyword\n    pattern: '分离逻辑|sep_apply'\n"
                     "    priority: 5\n"
        )
        on = ExecutionState(agent="prove", step_description="使用 sep_apply 改写")
        off = ExecutionState(agent="prove", step_description="对 n 做归纳")
        self.assertEqual(len(reg.match(on)), 1)
        self.assertEqual(reg.match(off), [])

    def test_tactic_history(self) -> None:
        reg = self._registry_with(
            triggers="triggers:\n  - type: tactic_history\n    pattern: 'induction'\n"
                     "    priority: 5\n"
        )
        on = ExecutionState(agent="prove", recent_tactics=("intros x.", "induction l."))
        off = ExecutionState(agent="prove", recent_tactics=("intros x.", "rewrite H."))
        self.assertEqual(len(reg.match(on)), 1)
        self.assertEqual(reg.match(off), [])

    def test_retry_threshold(self) -> None:
        reg = self._registry_with(
            triggers="triggers:\n  - type: retry_threshold\n    threshold: 2\n"
                     "    priority: 5\n"
        )
        on = ExecutionState(agent="prove", retry_count=3)
        off = ExecutionState(agent="prove", retry_count=1)
        self.assertEqual(len(reg.match(on)), 1)
        self.assertEqual(reg.match(off), [])

    def test_always_trigger(self) -> None:
        reg = self._registry_with(
            triggers="triggers:\n  - type: always\n    priority: 1\n"
        )
        self.assertEqual(len(reg.match(ExecutionState(agent="prove"))), 1)
        # But still respects per-agent filter:
        self.assertEqual(reg.match(ExecutionState(agent="idea-plan")), [])

    # ---- priority ordering --------------------------------------------

    def test_priority_ordering(self) -> None:
        _make_skill(
            self.tmp,
            rel="a",
            frontmatter=(
                "name: low\ndescription: a\n"
                "agents: [prove]\n"
                "priority_base: 1\n"
                "triggers:\n  - type: always\n    priority: 1\n"
            ),
        )
        _make_skill(
            self.tmp,
            rel="b",
            frontmatter=(
                "name: high\ndescription: b\n"
                "agents: [prove]\n"
                "priority_base: 1\n"
                "triggers:\n  - type: always\n    priority: 50\n"
            ),
        )
        reg = SkillRegistry.from_dirs([self.tmp])
        result = reg.match(ExecutionState(agent="prove"))
        self.assertEqual([a.entry.name for a in result], ["high", "low"])


if __name__ == "__main__":
    unittest.main()
