"""Smoke test for the bundled ``skills/`` directory.

Catches typos / YAML issues / pattern-pollution in the real skill files
without spinning up a live LLM session.
"""
from __future__ import annotations

import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from core.skill_loader import DEFAULT_AGENT_NAMES, load_skills_from_dirs  # noqa: E402
from core.skill_registry import (  # noqa: E402
    ExecutionState,
    SkillRegistry,
)

REPO_SKILLS_DIR = Path(__file__).resolve().parents[1] / "skills"


class TestBundledSkills(unittest.TestCase):
    def setUp(self) -> None:
        if not REPO_SKILLS_DIR.exists():
            self.skipTest("skills/ directory not present in this checkout")

    def test_all_skills_load_cleanly(self) -> None:
        skills = load_skills_from_dirs([REPO_SKILLS_DIR])
        self.assertGreater(len(skills), 0)
        names = {s.name for s in skills}
        self.assertEqual(len(names), len(skills), "duplicate skill names!")
        # Sanity: each declared agent must be one of the canonical names.
        for s in skills:
            for a in s.agents:
                self.assertIn(a, DEFAULT_AGENT_NAMES, msg=f"{s.name}.agents")

    def test_registry_builds_without_conflict(self) -> None:
        reg = SkillRegistry.from_dirs([REPO_SKILLS_DIR])
        self.assertGreater(len(reg), 0)
        # Each agent should have at least one skill.
        for agent in DEFAULT_AGENT_NAMES:
            with self.subTest(agent=agent):
                entries = reg.for_agent(agent)
                self.assertGreater(
                    len(entries), 0,
                    msg=f"no skills declared for agent {agent}",
                )

    def test_sep_logic_pattern_negative(self) -> None:
        """Trigger pollution check: irrelevant goal text MUST NOT activate
        sep-logic skills."""
        reg = SkillRegistry.from_dirs([REPO_SKILLS_DIR])
        irrelevant = ExecutionState(
            agent="prove",
            goal_text="forall n m : nat, n + m = m + n",
            step_description="对 n 做归纳",
            recent_tactics=("intros n m.",),
        )
        names = {a.entry.name for a in reg.match(irrelevant)}
        self.assertNotIn("tactics-sep-logic", names)
        self.assertNotIn("sep-logic-planning", names)

    def test_sep_logic_pattern_positive(self) -> None:
        reg = SkillRegistry.from_dirs([REPO_SKILLS_DIR])
        sep_state = ExecutionState(
            agent="prove",
            goal_text="P x y |-- Q x y",
            step_description="使用 sep_apply 收尾",
            recent_tactics=(),
        )
        names = {a.entry.name for a in reg.match(sep_state)}
        self.assertIn("vc-separation-logic-tactics", names)
        self.assertNotIn("vc-proving", names)

    def test_refinement_planning_triggers_for_idea(self) -> None:
        reg = SkillRegistry.from_dirs([REPO_SKILLS_DIR])
        st = ExecutionState(
            agent="idea-plan",
            goal_text="safeExec ATrue (repeat_break body st) X",
            step_description="规划 refinement execution side 的证明路线",
        )
        names = {a.entry.name for a in reg.match(st)}
        self.assertIn("vc-refinement-planning", names)
        self.assertNotIn("vc-proving", names)

    def test_error_recovery_triggers_on_error(self) -> None:
        reg = SkillRegistry.from_dirs([REPO_SKILLS_DIR])
        if reg.get("error-recovery") is None:
            self.skipTest("error-recovery skill not present in this checkout")
        st = ExecutionState(
            agent="prove",
            goal_text="x = x",
            last_error="Cannot find a declaration of foo_lemma",
        )
        names = {a.entry.name for a in reg.match(st)}
        self.assertIn("error-recovery", names)

    def test_vc_proving_reference_cases_declared(self) -> None:
        reg = SkillRegistry.from_dirs([REPO_SKILLS_DIR])
        vc = reg.get("vc-proving")
        if vc is None:
            self.skipTest("vc-proving archive skill not present in this checkout")
        self.assertIsNotNone(vc)
        assert vc is not None
        expected = {
            "LLM_friendly_cases/sum_proof_manual.v",
            "LLM_friendly_cases/sll_proof_manual.v",
            "LLM_friendly_cases/functional_queue_proof_manual.v",
            "LLM_friendly_cases/sll_merge_rel_proof_manual.v",
            "LLM_friendly_cases/kmp_rel_proof_manual.v",
        }
        self.assertTrue(expected.issubset(set(vc.resources)))
        for resource in expected:
            with self.subTest(resource=resource):
                path = vc.resource_path(resource)
                self.assertIsNotNone(path)
                self.assertTrue(path.exists())

    def test_split_vc_skills_have_expected_resources(self) -> None:
        reg = SkillRegistry.from_dirs([REPO_SKILLS_DIR])
        plan_skill = reg.get("vc-refinement-planning")
        judge_skill = reg.get("vc-refinement-judging")
        prove_skill = reg.get("vc-separation-logic-tactics")
        self.assertIsNotNone(plan_skill)
        self.assertIsNotNone(judge_skill)
        self.assertIsNotNone(prove_skill)
        assert plan_skill is not None
        assert judge_skill is not None
        assert prove_skill is not None
        # idea-plan and idea-judge are now physically split into two skills
        # so judge prompts no longer pay for the planner's resource catalogue.
        self.assertEqual(plan_skill.agents, ("idea-plan",))
        self.assertEqual(judge_skill.agents, ("idea-judge",))
        self.assertEqual(prove_skill.agents, ("prove",))
        # planner still owns the refinement / case / search resources.
        for required in (
            "refinement-proof-tactics.md",
            "planning-templates.md",
            "lemma-search-policy.md",
            "template-case-index.md",
        ):
            with self.subTest(resource=required):
                self.assertIn(required, plan_skill.resources)
        # judge stays light: zero declared resources by design (it can still
        # cross-load planner resources via <load_resource skill="..."/> when
        # truly needed, but they are not auto-discoverable for it).
        self.assertEqual(judge_skill.resources, ())
        self.assertIn(
            "separation-logic-whole-proof-tactics.md",
            prove_skill.resources,
        )


if __name__ == "__main__":
    unittest.main()
