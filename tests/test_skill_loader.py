"""Unit tests for ``core.skill_loader``.

These tests exercise the cheap defences against the four design pitfalls:

* trigger pollution (banned regex patterns, too-short patterns, invalid types)
* skill-name regex / mandatory fields
* resource path traversal (``../`` and slashes are forbidden)
* lazy-vs-eager: bodies are loaded eagerly so we can read them later
  without re-touching the disk.
"""
from __future__ import annotations

import shutil
import sys
import tempfile
import unittest
from pathlib import Path

# Allow tests to be run with `python -m unittest` from the repository root.
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from core.skill_loader import (  # noqa: E402
    SkillLoadError,
    load_skills_from_dirs,
    parse_skill_md,
)


def _write(path: Path, content: str) -> Path:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(content, encoding="utf-8")
    return path


class TestSkillLoader(unittest.TestCase):
    def setUp(self) -> None:
        self.tmp = Path(tempfile.mkdtemp(prefix="skill_loader_"))

    def tearDown(self) -> None:
        shutil.rmtree(self.tmp, ignore_errors=True)

    def test_basic_skill_loads(self) -> None:
        _write(
            self.tmp / "shared/foo/SKILL.md",
            (
                "---\n"
                "name: foo\n"
                "description: hello\n"
                "agents: [prove]\n"
                "triggers:\n"
                "  - type: always\n"
                "    priority: 3\n"
                "---\n"
                "BODY\n"
            ),
        )
        skills = load_skills_from_dirs([self.tmp])
        self.assertEqual(len(skills), 1)
        s = skills[0]
        self.assertEqual(s.name, "foo")
        self.assertEqual(s.agents, ("prove",))
        self.assertEqual(len(s.triggers), 1)
        self.assertGreater(s.estimated_tokens, 0)
        self.assertIn("BODY", s.body)

    def test_auto_name_from_path(self) -> None:
        _write(
            self.tmp / "shared/bar/SKILL.md",
            "---\ndescription: x\n---\nbody\n",
        )
        skills = load_skills_from_dirs([self.tmp])
        self.assertEqual(len(skills), 1)
        # Auto-derived name uses the path segments under the search root.
        self.assertEqual(skills[0].name, "shared-bar")

    def test_missing_frontmatter_raises(self) -> None:
        _write(self.tmp / "x/SKILL.md", "no frontmatter\n")
        with self.assertRaises(SkillLoadError):
            load_skills_from_dirs([self.tmp])

    def test_missing_description_raises(self) -> None:
        _write(
            self.tmp / "x/SKILL.md",
            "---\nname: x\n---\nbody\n",
        )
        with self.assertRaises(SkillLoadError):
            load_skills_from_dirs([self.tmp])

    def test_invalid_yaml_raises(self) -> None:
        _write(
            self.tmp / "x/SKILL.md",
            "---\nname: : :\n---\nbody\n",
        )
        with self.assertRaises(SkillLoadError):
            load_skills_from_dirs([self.tmp])

    # --- trigger-pollution defences ---------------------------------------

    def test_banned_pattern_rejected(self) -> None:
        for pat in [".+", ".*", "."]:
            with self.subTest(pat=pat):
                _write(
                    self.tmp / "x/SKILL.md",
                    (
                        "---\nname: x\ndescription: y\n"
                        "triggers:\n"
                        f"  - type: goal_pattern\n    pattern: \"{pat}\"\n"
                        "---\nbody\n"
                    ),
                )
                with self.assertRaises(SkillLoadError) as cm:
                    parse_skill_md(self.tmp / "x/SKILL.md")
                self.assertIn("too broad", str(cm.exception))

    def test_too_short_pattern_rejected(self) -> None:
        _write(
            self.tmp / "x/SKILL.md",
            (
                "---\nname: x\ndescription: y\n"
                "triggers:\n  - type: goal_pattern\n    pattern: \"a\"\n"
                "---\nbody\n"
            ),
        )
        with self.assertRaises(SkillLoadError):
            parse_skill_md(self.tmp / "x/SKILL.md")

    def test_invalid_trigger_type_rejected(self) -> None:
        _write(
            self.tmp / "x/SKILL.md",
            (
                "---\nname: x\ndescription: y\n"
                "triggers:\n  - type: bogus\n    priority: 1\n"
                "---\nbody\n"
            ),
        )
        with self.assertRaises(SkillLoadError):
            parse_skill_md(self.tmp / "x/SKILL.md")

    def test_resource_subdirectories_allowed(self) -> None:
        _write(
            self.tmp / "x/SKILL.md",
            (
                "---\nname: x\ndescription: y\n"
                "resources: ['LLM_friendly_cases/sll_proof_manual.v']\n"
                "triggers:\n  - type: always\n    priority: 1\n"
                "---\nbody\n"
            ),
        )
        skill = parse_skill_md(self.tmp / "x/SKILL.md")
        self.assertEqual(
            skill.resources,
            ("LLM_friendly_cases/sll_proof_manual.v",),
        )

    def test_resource_traversal_rejected(self) -> None:
        for bad in ["../etc/passwd", "/abs/file.md", "..\\file.md", "sub/../dir.md"]:
            with self.subTest(bad=bad):
                _write(
                    self.tmp / "x/SKILL.md",
                    (
                        "---\nname: x\ndescription: y\n"
                        f"resources: ['{bad}']\n"
                        "triggers:\n  - type: always\n    priority: 1\n"
                        "---\nbody\n"
                    ),
                )
                with self.assertRaises(SkillLoadError):
                    parse_skill_md(self.tmp / "x/SKILL.md")

    def test_eager_body_loaded(self) -> None:
        md = _write(
            self.tmp / "x/SKILL.md",
            (
                "---\nname: x\ndescription: y\n"
                "triggers:\n  - type: always\n    priority: 1\n"
                "---\nbody-content\n"
            ),
        )
        skills = load_skills_from_dirs([self.tmp])
        # Modify the file on disk after load — body should still be the
        # eagerly-cached version.
        md.write_text("---\nname: x\ndescription: z\n---\noverwritten\n",
                      encoding="utf-8")
        self.assertIn("body-content", skills[0].body)


if __name__ == "__main__":
    unittest.main()
