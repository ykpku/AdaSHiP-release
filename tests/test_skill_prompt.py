"""Unit tests for ``core.skill_prompt`` — prompt assembly + budget + load tags.

Verifies the four-stage progressive disclosure:

1. Listing always shown (Stage 1).
2. Triggered skills get their bodies injected (Stage 2).
3. ``<load_skill>`` directive is parsed and force-loads on the next turn
   even when no trigger matched (Stage 3).
4. ``<load_resource>`` directive surfaces resource files (Stage 4).

Plus the budget runaway defences:

* ``hard_token_cap`` drops oversized stuff with a structured note.
* ``per_skill_cap`` rejects individual skills that grew too large.
"""
from __future__ import annotations

import shutil
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from core.skill_prompt import (  # noqa: E402
    BudgetSettings,
    assemble_system_prompt,
    parse_load_directives,
    strip_load_directives,
)
from core.skill_registry import ExecutionState, SkillRegistry  # noqa: E402


def _make(
    tmp: Path,
    *,
    rel: str,
    name: str,
    description: str = "test skill",
    triggers: str = "  - type: always\n    priority: 1\n",
    agents: str = "[prove]",
    body: str = "BODY",
    extra_meta: str = "",
    resource_files: dict[str, str] | None = None,
) -> None:
    p = tmp / rel / "SKILL.md"
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text(
        f"---\nname: {name}\ndescription: {description}\nagents: {agents}\n"
        f"{extra_meta}triggers:\n{triggers}---\n{body}\n",
        encoding="utf-8",
    )
    if resource_files:
        for fname, content in resource_files.items():
            rp = tmp / rel / "resources" / fname
            rp.parent.mkdir(parents=True, exist_ok=True)
            rp.write_text(content, encoding="utf-8")


class TestAssembly(unittest.TestCase):
    def setUp(self) -> None:
        self.tmp = Path(tempfile.mkdtemp(prefix="skill_prompt_"))

    def tearDown(self) -> None:
        shutil.rmtree(self.tmp, ignore_errors=True)

    # ---- 1. listing always shown ----

    def test_listing_appears_when_no_match(self) -> None:
        _make(
            self.tmp,
            rel="a",
            name="ax",
            triggers="  - type: goal_pattern\n    pattern: 'never_matches'\n"
                     "    priority: 1\n",
        )
        reg = SkillRegistry.from_dirs([self.tmp])
        out = assemble_system_prompt(
            "BASE",
            registry=reg,
            state=ExecutionState(agent="prove", goal_text="x = x"),
        )
        self.assertIn("可用 skill 清单", out.text)
        self.assertIn("ax", out.text)
        self.assertNotIn("BODY", out.text)
        self.assertEqual(out.activated, ())

    # ---- 2. triggered skills get full bodies ----

    def test_triggered_skill_injected(self) -> None:
        _make(
            self.tmp,
            rel="a",
            name="ax",
            triggers="  - type: goal_pattern\n    pattern: '\\\\|--'\n"
                     "    priority: 5\n",
        )
        reg = SkillRegistry.from_dirs([self.tmp])
        out = assemble_system_prompt(
            "BASE",
            registry=reg,
            state=ExecutionState(agent="prove", goal_text="P |-- Q"),
        )
        self.assertIn("BODY", out.text)
        self.assertEqual(out.activated, ("ax",))

    def test_already_loaded_marker(self) -> None:
        _make(
            self.tmp,
            rel="a",
            name="ax",
            triggers="  - type: always\n    priority: 1\n",
        )
        reg = SkillRegistry.from_dirs([self.tmp])
        out = assemble_system_prompt(
            "BASE",
            registry=reg,
            state=ExecutionState(agent="prove"),
            already_loaded={"ax"},
        )
        self.assertIn("[已激活·提醒]", out.text)
        self.assertNotIn("[自动激活]", out.text)

    # ---- 3. force-load (<load_skill>) ----

    def test_force_load_skill(self) -> None:
        _make(
            self.tmp,
            rel="a",
            name="never",
            triggers="  - type: goal_pattern\n    pattern: 'never_matches'\n"
                     "    priority: 1\n",
        )
        reg = SkillRegistry.from_dirs([self.tmp])
        # state doesn't trigger anything, but force-load activates it
        out = assemble_system_prompt(
            "BASE",
            registry=reg,
            state=ExecutionState(agent="prove", goal_text="nope"),
            extra_force_load={"never"},
        )
        self.assertIn("[显式加载]", out.text)
        self.assertIn("never", out.activated)

    def test_force_load_unknown_is_noted(self) -> None:
        _make(
            self.tmp,
            rel="a",
            name="ax",
            triggers="  - type: always\n    priority: 1\n",
        )
        reg = SkillRegistry.from_dirs([self.tmp])
        out = assemble_system_prompt(
            "BASE",
            registry=reg,
            state=ExecutionState(agent="prove"),
            extra_force_load={"does-not-exist"},
        )
        self.assertTrue(any("does-not-exist" in n for n in out.notes))

    # ---- 4. resource loading ----

    def test_resource_injection(self) -> None:
        _make(
            self.tmp,
            rel="a",
            name="rx",
            triggers="  - type: always\n    priority: 1\n",
            extra_meta="resources: ['help.md']\n",
            resource_files={"help.md": "RESOURCE-CONTENT"},
        )
        reg = SkillRegistry.from_dirs([self.tmp])
        out = assemble_system_prompt(
            "BASE",
            registry=reg,
            state=ExecutionState(agent="prove"),
            extra_resources=[("rx", "help.md")],
        )
        self.assertIn("RESOURCE-CONTENT", out.text)

    def test_undeclared_resource_noted(self) -> None:
        _make(
            self.tmp,
            rel="a",
            name="rx",
            triggers="  - type: always\n    priority: 1\n",
        )
        reg = SkillRegistry.from_dirs([self.tmp])
        out = assemble_system_prompt(
            "BASE",
            registry=reg,
            state=ExecutionState(agent="prove"),
            extra_resources=[("rx", "missing.md")],
        )
        self.assertTrue(any("missing.md" in n for n in out.notes))

    # ---- budget defences ----

    def test_per_skill_cap_drops_oversize(self) -> None:
        big = "x " * 8000  # ~ 4500 tokens by our 3.5 chars/tok estimator
        _make(
            self.tmp,
            rel="a",
            name="big",
            triggers="  - type: always\n    priority: 1\n",
            body=big,
        )
        reg = SkillRegistry.from_dirs([self.tmp])
        out = assemble_system_prompt(
            "BASE",
            registry=reg,
            state=ExecutionState(agent="prove"),
            budget=BudgetSettings(per_skill_cap=100, hard_token_cap=10_000),
        )
        self.assertIn("big", out.skipped_for_budget)
        self.assertNotIn("big", out.activated)

    def test_hard_token_cap_safety_net(self) -> None:
        _make(
            self.tmp,
            rel="a",
            name="ax",
            triggers="  - type: always\n    priority: 1\n",
            body="content " * 200,
        )
        _make(
            self.tmp,
            rel="b",
            name="bx",
            triggers="  - type: always\n    priority: 5\n",
            body="content " * 200,
        )
        reg = SkillRegistry.from_dirs([self.tmp])
        # Tight cap so only one skill fits.
        out = assemble_system_prompt(
            "BASE",
            registry=reg,
            state=ExecutionState(agent="prove"),
            budget=BudgetSettings(per_skill_cap=10000, hard_token_cap=600),
        )
        self.assertEqual(len(out.activated) + len(out.skipped_for_budget), 2)
        self.assertGreaterEqual(len(out.skipped_for_budget), 1)


class TestLoadDirectiveParsing(unittest.TestCase):
    def test_parse_skill_tag(self) -> None:
        text = "ok\n<load_skill name=\"foo\"/>\nmore"
        d = parse_load_directives(text)
        self.assertEqual(d.skills, ("foo",))
        self.assertEqual(d.resources, ())

    def test_parse_resource_tag(self) -> None:
        text = "<load_resource skill=\"foo\" file=\"bar.md\"/>"
        d = parse_load_directives(text)
        self.assertEqual(d.resources, (("foo", "bar.md"),))

    def test_dedup(self) -> None:
        text = (
            "<load_skill name='a'/>"
            "<load_skill name=\"a\"/>"
            "<load_skill name='b'/>"
        )
        d = parse_load_directives(text)
        self.assertEqual(d.skills, ("a", "b"))

    def test_strip_directives(self) -> None:
        text = "head <load_skill name=\"x\"/> tail"
        cleaned = strip_load_directives(text)
        self.assertNotIn("<load_skill", cleaned)
        self.assertIn("head", cleaned)
        self.assertIn("tail", cleaned)


if __name__ == "__main__":
    unittest.main()
