"""Skill registry — keeps loaded skills, indexes them per agent, and
matches the live :class:`ExecutionState` against trigger rules.

This is the public API used by :class:`agents.idea_agent.IdeaAgent`,
:class:`agents.prove_agent.ProveAgent`, and the orchestrator.

Three things matter here:

1. **Naming uniqueness** — a skill name is globally unique. If two
   ``SKILL.md`` files declare the same ``name``, registration raises a
   :class:`SkillConflictError` so the misconfiguration is loud.
2. **Per-agent listings** — each agent only ever sees skills declared
   for it. Skills can opt into multiple agents via ``agents:`` field.
3. **Trigger matching** — the registry exposes :meth:`match` which
   takes an :class:`ExecutionState` snapshot and returns the activated
   skills sorted by priority (highest first). Patterns are cached
   so the matcher is allocation-cheap on the hot path.
"""
from __future__ import annotations

import logging
from dataclasses import dataclass, field
from pathlib import Path
from typing import Iterable, Sequence

from core.skill_loader import (
    DEFAULT_AGENT_NAMES,
    SkillEntry,
    SkillTrigger,
    load_skills_from_dirs,
)

log = logging.getLogger(__name__)

__all__ = [
    "SkillRegistry",
    "SkillConflictError",
    "ExecutionState",
    "ActivatedSkill",
]


class SkillConflictError(RuntimeError):
    """Raised when two skills register under the same name."""


# ---------------------------------------------------------------------------
# Execution state
# ---------------------------------------------------------------------------


@dataclass
class ExecutionState:
    """A snapshot of the live proof loop, used by trigger evaluation.

    All fields default to safe empty values so callers can construct
    partial states. The orchestrator builds full states; lower-stakes
    callsites (e.g. unit tests) need only set the relevant pieces.
    """

    agent: str = ""                              # idea-plan | idea-judge | prove
    goal_text: str = ""                          # current rocq-mcp goal block
    statement: str = ""                          # raw lemma statement
    step_description: str = ""                   # idea-agent step natural-language
    step_expected_tactic: str = ""
    step_expected_state_change: str = ""
    last_error: str = ""                         # rocq-mcp / parser error, if any
    recent_tactics: tuple[str, ...] = ()         # last few tactics submitted
    retry_count: int = 0                         # within current step
    revision_count: int = 0                      # within current step
    func: str = ""                               # owning function
    theorem: str = ""
    extra: dict[str, str] = field(default_factory=dict)

    @property
    def history_blob(self) -> str:
        """Joined string of recent tactics, used by `tactic_history` rules."""
        return "\n".join(self.recent_tactics)


# ---------------------------------------------------------------------------
# Activation result
# ---------------------------------------------------------------------------


@dataclass
class ActivatedSkill:
    """A single skill activated for the current turn."""

    entry: SkillEntry
    matched_triggers: tuple[SkillTrigger, ...]
    score: int

    @property
    def name(self) -> str:
        return self.entry.name


# ---------------------------------------------------------------------------
# Registry
# ---------------------------------------------------------------------------


class SkillRegistry:
    """Holds loaded skills and answers ``match(state) -> ActivatedSkill[]``."""

    def __init__(self) -> None:
        self._by_name: dict[str, SkillEntry] = {}
        self._by_agent: dict[str, list[SkillEntry]] = {}

    # ------------------------------------------------------------------
    # Construction
    # ------------------------------------------------------------------

    @classmethod
    def from_dirs(
        cls,
        dirs: Iterable[Path | str],
        *,
        on_error: str = "raise",
    ) -> "SkillRegistry":
        """Build a registry by scanning ``dirs`` for SKILL.md files."""
        reg = cls()
        for entry in load_skills_from_dirs(dirs, on_error=on_error):
            reg.register(entry)
        return reg

    def register(self, entry: SkillEntry) -> None:
        """Register a single :class:`SkillEntry`. Raises on name conflict."""
        existing = self._by_name.get(entry.name)
        if existing is not None and existing.path != entry.path:
            raise SkillConflictError(
                f"Duplicate skill name {entry.name!r}: "
                f"already registered from {existing.path}, "
                f"refusing to register from {entry.path}"
            )
        self._by_name[entry.name] = entry
        for agent in entry.agents:
            self._by_agent.setdefault(agent, []).append(entry)

    # ------------------------------------------------------------------
    # Introspection
    # ------------------------------------------------------------------

    def __len__(self) -> int:
        return len(self._by_name)

    def __contains__(self, name: object) -> bool:
        return isinstance(name, str) and name in self._by_name

    @property
    def all_skills(self) -> list[SkillEntry]:
        return list(self._by_name.values())

    def get(self, name: str) -> SkillEntry | None:
        return self._by_name.get(name)

    def for_agent(self, agent: str) -> list[SkillEntry]:
        return list(self._by_agent.get(agent, ()))

    def known_agents(self) -> list[str]:
        return sorted(self._by_agent.keys())

    # ------------------------------------------------------------------
    # Trigger matching
    # ------------------------------------------------------------------

    def match(self, state: ExecutionState) -> list[ActivatedSkill]:
        """Return all skills whose triggers match ``state``.

        The list is sorted by total score (sum of matched-trigger
        priorities + ``priority_base``) descending. Skills with no
        triggers (or whose triggers all reject) are *not* returned;
        if a skill should always be on, declare an ``always`` trigger.
        """
        agent = state.agent or ""
        candidates = self._by_agent.get(agent, ())
        out: list[ActivatedSkill] = []
        for entry in candidates:
            matched, score = _evaluate_triggers(entry.triggers, state)
            if not matched:
                continue
            total = score + entry.priority_base
            out.append(
                ActivatedSkill(
                    entry=entry, matched_triggers=tuple(matched), score=total,
                )
            )
        out.sort(key=lambda a: (-a.score, a.entry.name))
        return out


# ---------------------------------------------------------------------------
# Trigger evaluation
# ---------------------------------------------------------------------------


def _evaluate_triggers(
    triggers: Sequence[SkillTrigger], state: ExecutionState
) -> tuple[list[SkillTrigger], int]:
    """Return (matched_triggers, total_priority)."""
    matched: list[SkillTrigger] = []
    score = 0
    for t in triggers:
        if _trigger_matches(t, state):
            matched.append(t)
            score += t.priority
    return matched, score


def _trigger_matches(trigger: SkillTrigger, state: ExecutionState) -> bool:
    if trigger.type == "always":
        return True
    if trigger.type == "retry_threshold":
        return state.retry_count >= trigger.threshold
    pat = trigger.pattern
    if pat is None:
        return False
    if trigger.type == "goal_pattern":
        return bool(state.goal_text and pat.search(state.goal_text))
    if trigger.type == "error_pattern":
        return bool(state.last_error and pat.search(state.last_error))
    if trigger.type == "step_keyword":
        haystack = "\n".join(
            x for x in (
                state.step_description,
                state.step_expected_tactic,
                state.step_expected_state_change,
            ) if x
        )
        return bool(haystack and pat.search(haystack))
    if trigger.type == "tactic_history":
        return bool(state.history_blob and pat.search(state.history_blob))
    return False
