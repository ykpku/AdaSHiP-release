"""Skill loader — parses ``SKILL.md`` files into :class:`SkillEntry` objects.

A *skill* is a directory containing ``SKILL.md`` with a YAML frontmatter
header and a Markdown body. Optional sub-files can live under
``resources/`` and are loaded on demand by the registry.

Frontmatter schema (all fields optional unless marked **required**)::

    ---
    name: tactics-sep-logic           # required (or auto-derived from path)
    description: 一句话简介，进入 listing  # required
    agents: [idea-plan, prove]        # default: ["idea-plan", "idea-judge", "prove"]
    when_to_use: |                    # optional, longer hint shown when triggered
      使用 sep_apply / entailer! 时阅读此 skill。
    triggers:                         # list of trigger rules (see below)
      - type: goal_pattern
        pattern: "\\|--"
        priority: 10
      - type: step_keyword
        pattern: "分离逻辑|sep_apply"
        priority: 7
    resources:                        # whitelisted files under <skill_dir>/resources/
      - lemma-search-strategy.md
    priority_base: 5                  # default tie-breaker (default 5)
    estimated_tokens: 0               # 0 → measured from body length
    ---
    <markdown body...>

Design notes
------------
* **Eager body load at construction**: avoids lock complexity in the
  registry and lets us pre-compute sizes once. Skill bodies are typically
  a few KB each, so total memory is negligible.
* **Strict YAML parsing**: any YAML error during load surfaces as a
  ``SkillLoadError`` so misconfiguration is loud and visible.
* **Pattern smell-checks**: trivially-broad regex like ``.+``, ``.*``,
  empty strings, are rejected at load time as a cheap defence against
  trigger pollution.
"""
from __future__ import annotations

import logging
import re
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Iterable

import yaml

log = logging.getLogger(__name__)

__all__ = [
    "SkillEntry",
    "SkillTrigger",
    "SkillLoadError",
    "load_skills_from_dirs",
    "parse_skill_md",
    "DEFAULT_AGENT_NAMES",
]


DEFAULT_AGENT_NAMES: tuple[str, ...] = (
    "idea-plan",
    "idea-judge",
    "prove",
    # CHiP decomposer agents (Contract-checked Hierarchical Proving).
    "decompose-triage",
    "decompose-skeleton",
)

# Regex patterns we refuse to accept — they would match almost anything
# and are the classic source of "trigger pollution".
_BANNED_PATTERNS: frozenset[str] = frozenset(
    {"", ".", ".+", ".*", ".+?", ".*?", "[\\s\\S]+", "[\\s\\S]*"}
)

_VALID_TRIGGER_TYPES: frozenset[str] = frozenset(
    {
        "goal_pattern",
        "error_pattern",
        "step_keyword",
        "tactic_history",
        "retry_threshold",
        "always",
    }
)


class SkillLoadError(RuntimeError):
    """Raised when a SKILL.md file fails to load or validate."""


@dataclass(frozen=True)
class SkillTrigger:
    """A single rule that decides whether a skill should be activated."""

    type: str                 # one of _VALID_TRIGGER_TYPES
    priority: int = 5
    pattern: re.Pattern[str] | None = None
    threshold: int = 0
    raw: str = ""             # original pattern string, for debugging


@dataclass
class SkillEntry:
    """An immutable description of a single skill, fully loaded."""

    name: str
    description: str
    when_to_use: str
    body: str
    agents: tuple[str, ...]
    triggers: tuple[SkillTrigger, ...]
    resources: tuple[str, ...]
    priority_base: int
    estimated_tokens: int
    path: Path
    source_dir: Path

    def applies_to(self, agent: str) -> bool:
        return agent in self.agents

    def resource_path(self, file_name: str) -> Path | None:
        """Return the absolute path of a declared resource, or None."""
        if file_name not in self.resources:
            return None
        base = (self.source_dir / "resources").resolve()
        candidate = (base / file_name).resolve()
        try:
            candidate.relative_to(base)
        except ValueError:
            return None
        return candidate


# ---------------------------------------------------------------------------
# Public loader API
# ---------------------------------------------------------------------------


def load_skills_from_dirs(
    skill_dirs: Iterable[Path | str],
    *,
    on_error: str = "raise",
) -> list[SkillEntry]:
    """Recursively scan ``skill_dirs`` for SKILL.md files.

    Parameters
    ----------
    skill_dirs:
        Search roots. Each directory is walked recursively; any folder
        directly containing a ``SKILL.md`` is treated as a skill.
    on_error:
        ``"raise"`` (default) re-raises :class:`SkillLoadError`;
        ``"warn"`` logs and skips the offending skill.
    """
    seen_dirs: set[Path] = set()
    out: list[SkillEntry] = []
    for raw in skill_dirs:
        root = Path(raw).expanduser().resolve()
        if not root.exists():
            log.debug("skill dir %s does not exist; skipping", root)
            continue
        for md in sorted(root.rglob("SKILL.md")):
            skill_dir = md.parent.resolve()
            if skill_dir in seen_dirs:
                continue
            seen_dirs.add(skill_dir)
            try:
                entry = parse_skill_md(md, root=root)
            except SkillLoadError as e:
                if on_error == "warn":
                    log.warning("ignoring broken skill at %s: %s", md, e)
                    continue
                raise
            out.append(entry)
    return out


# ---------------------------------------------------------------------------
# Frontmatter parser
# ---------------------------------------------------------------------------


_FRONTMATTER_RE = re.compile(
    r"\A---\s*\n(?P<meta>.*?)\n---\s*\n(?P<body>.*)\Z",
    re.S,
)


def parse_skill_md(md_path: Path, *, root: Path | None = None) -> SkillEntry:
    """Parse a single ``SKILL.md`` file."""
    md_path = Path(md_path)
    text = md_path.read_text(encoding="utf-8")
    m = _FRONTMATTER_RE.match(text)
    if not m:
        raise SkillLoadError(
            f"{md_path}: missing YAML frontmatter (file must start with '---')"
        )
    try:
        meta = yaml.safe_load(m.group("meta")) or {}
    except yaml.YAMLError as e:
        raise SkillLoadError(f"{md_path}: invalid YAML frontmatter: {e}") from e
    if not isinstance(meta, dict):
        raise SkillLoadError(
            f"{md_path}: frontmatter must be a mapping, got {type(meta).__name__}"
        )

    body = (m.group("body") or "").strip()
    if not body:
        raise SkillLoadError(f"{md_path}: skill body is empty")

    # ---- Required fields with sensible auto-fallbacks --------------------
    name = str(meta.get("name") or "").strip()
    if not name:
        # Auto-derive from the directory path relative to the search root.
        if root is not None:
            try:
                rel = md_path.parent.resolve().relative_to(root)
                name = "-".join(p for p in rel.parts if p)
            except ValueError:
                name = md_path.parent.name
        else:
            name = md_path.parent.name
    if not _NAME_RE.match(name):
        raise SkillLoadError(
            f"{md_path}: invalid skill name {name!r} "
            f"(allowed chars: letters, digits, dash, underscore, slash)"
        )

    description = str(meta.get("description") or "").strip()
    if not description:
        raise SkillLoadError(f"{md_path}: 'description' is required")
    # Soft-cap descriptions in listings — preserve full text for resource use.
    if len(description) > 400:
        log.warning(
            "skill %s: description is %d chars (>400); listing will truncate.",
            name,
            len(description),
        )

    when_to_use = str(meta.get("when_to_use") or "").strip()

    agents_raw = meta.get("agents")
    agents: tuple[str, ...]
    if agents_raw is None:
        agents = DEFAULT_AGENT_NAMES
    elif isinstance(agents_raw, str):
        agents = (agents_raw.strip(),)
    elif isinstance(agents_raw, list):
        cleaned = tuple(str(a).strip() for a in agents_raw if str(a).strip())
        if not cleaned:
            raise SkillLoadError(f"{md_path}: 'agents' list is empty")
        agents = cleaned
    else:
        raise SkillLoadError(
            f"{md_path}: 'agents' must be a string or list, got {type(agents_raw).__name__}"
        )

    triggers = _parse_triggers(meta.get("triggers"), md_path=md_path)

    resources_raw = meta.get("resources") or []
    if not isinstance(resources_raw, list):
        raise SkillLoadError(f"{md_path}: 'resources' must be a list of file names")
    resources_clean: list[str] = []
    for r in resources_raw:
        s = str(r).strip()
        if not s:
            continue
        resource_path = Path(s)
        if (
            resource_path.is_absolute()
            or "\\" in s
            or any(part == ".." for part in resource_path.parts)
        ):
            raise SkillLoadError(
                f"{md_path}: resource path {s!r} must be relative to resources/ "
                f"and must not contain absolute paths, backslashes, or '..'"
            )
        resources_clean.append(s)

    priority_base = _coerce_int(
        meta.get("priority_base", 5), field_name="priority_base", path=md_path
    )

    explicit_tokens = _coerce_int(
        meta.get("estimated_tokens", 0),
        field_name="estimated_tokens",
        path=md_path,
    )
    estimated_tokens = (
        explicit_tokens if explicit_tokens > 0 else _approx_tokens(body)
    )

    return SkillEntry(
        name=name,
        description=description,
        when_to_use=when_to_use,
        body=body,
        agents=agents,
        triggers=triggers,
        resources=tuple(resources_clean),
        priority_base=priority_base,
        estimated_tokens=estimated_tokens,
        path=md_path.resolve(),
        source_dir=md_path.parent.resolve(),
    )


# ---------------------------------------------------------------------------
# Helpers
# ---------------------------------------------------------------------------


_NAME_RE = re.compile(r"^[A-Za-z0-9_][A-Za-z0-9_\-./]*$")


def _coerce_int(value: Any, *, field_name: str, path: Path) -> int:
    if isinstance(value, bool):  # bool is an int subclass — exclude.
        raise SkillLoadError(
            f"{path}: '{field_name}' must be an int, got bool"
        )
    if isinstance(value, int):
        return value
    if isinstance(value, str) and value.strip().lstrip("-").isdigit():
        return int(value.strip())
    raise SkillLoadError(
        f"{path}: '{field_name}' must be an int, got {value!r}"
    )


def _parse_triggers(raw: Any, *, md_path: Path) -> tuple[SkillTrigger, ...]:
    if raw is None:
        return ()
    if not isinstance(raw, list):
        raise SkillLoadError(
            f"{md_path}: 'triggers' must be a list, got {type(raw).__name__}"
        )
    out: list[SkillTrigger] = []
    for i, t in enumerate(raw):
        if not isinstance(t, dict):
            raise SkillLoadError(
                f"{md_path}: triggers[{i}] must be a mapping"
            )
        ttype = str(t.get("type") or "").strip()
        if ttype not in _VALID_TRIGGER_TYPES:
            raise SkillLoadError(
                f"{md_path}: triggers[{i}].type {ttype!r} is invalid; "
                f"allowed: {sorted(_VALID_TRIGGER_TYPES)}"
            )
        priority = _coerce_int(
            t.get("priority", 5),
            field_name=f"triggers[{i}].priority",
            path=md_path,
        )
        if ttype == "always":
            out.append(SkillTrigger(type=ttype, priority=priority, raw="always"))
            continue
        if ttype == "retry_threshold":
            threshold = _coerce_int(
                t.get("threshold", 1),
                field_name=f"triggers[{i}].threshold",
                path=md_path,
            )
            if threshold < 0:
                raise SkillLoadError(
                    f"{md_path}: triggers[{i}].threshold must be >= 0"
                )
            out.append(
                SkillTrigger(
                    type=ttype, priority=priority, threshold=threshold,
                    raw=f"retry_threshold>={threshold}",
                )
            )
            continue
        # Pattern-based triggers
        pat = t.get("pattern")
        if not isinstance(pat, str):
            raise SkillLoadError(
                f"{md_path}: triggers[{i}].pattern must be a string"
            )
        if pat.strip() in _BANNED_PATTERNS:
            raise SkillLoadError(
                f"{md_path}: triggers[{i}].pattern={pat!r} is too broad; "
                f"such patterns cause trigger pollution and are forbidden"
            )
        if len(pat.strip()) < 2:
            raise SkillLoadError(
                f"{md_path}: triggers[{i}].pattern must be >= 2 chars"
            )
        try:
            compiled = re.compile(pat)
        except re.error as e:
            raise SkillLoadError(
                f"{md_path}: triggers[{i}].pattern is not valid regex: {e}"
            ) from e
        out.append(
            SkillTrigger(
                type=ttype, priority=priority, pattern=compiled, raw=pat,
            )
        )
    return tuple(out)


def _approx_tokens(text: str) -> int:
    """Rough English+CJK token estimator (4 chars/tok upper-bound).

    Adequate for 100% budget bookkeeping — we only need ballpark numbers
    to avoid runaway, not precise tokenization.
    """
    if not text:
        return 0
    # Approximate: 1 token ~= 3.5 chars for mixed CJK+English skills.
    return max(1, int(len(text) / 3.5) + 1)
