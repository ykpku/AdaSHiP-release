"""Data models shared by the prover memory subsystem."""

from __future__ import annotations

import datetime as _dt
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

MEMORY_TYPES = {"proof_pattern", "failure_pattern", "lemma_knowledge"}
ACTIVE_STATUSES = {"active", "pending", "dormant"}
RETRIEVABLE_STATUSES = {"active", "dormant"}


def utc_now() -> str:
    return _dt.datetime.now(_dt.UTC).isoformat(timespec="seconds").replace("+00:00", "Z")


@dataclass
class MemoryItem:
    """One Markdown-backed memory card."""

    id: str
    type: str
    path: Path
    title: str = ""
    description: str = ""
    body: str = ""
    confidence: float = 5.0
    status: str = "active"
    review_status: str = "unreviewed"
    tags: list[str] = field(default_factory=list)
    agents: list[str] = field(default_factory=list)
    related_patterns: list[str] = field(default_factory=list)
    related_failures: list[str] = field(default_factory=list)
    related_lemmas: list[str] = field(default_factory=list)
    source_vcs: list[str] = field(default_factory=list)
    usage_count: int = 0
    success_count: int = 0
    failure_count: int = 0
    last_used_at: str | None = None
    created_at: str = ""
    updated_at: str = ""
    merged_into: str | None = None
    metadata: dict[str, Any] = field(default_factory=dict)

    @property
    def summary(self) -> str:
        if self.description:
            return self.description.strip()
        for line in self.body.splitlines():
            stripped = line.strip()
            if stripped and not stripped.startswith("#"):
                return stripped[:240]
        return self.title or self.id

    @property
    def is_active_for_retrieval(self) -> bool:
        return self.status in RETRIEVABLE_STATUSES and not self.merged_into

    def to_frontmatter(self) -> dict[str, Any]:
        meta = dict(self.metadata)
        meta.update(
            {
                "id": self.id,
                "type": self.type,
                "name": self.title,
                "description": self.description,
                "confidence": round(float(self.confidence), 3),
                "status": self.status,
                "review_status": self.review_status,
                "tags": self.tags,
                "agents": self.agents,
                "related_patterns": self.related_patterns,
                "related_failures": self.related_failures,
                "related_lemmas": self.related_lemmas,
                "source_vcs": self.source_vcs,
                "usage_count": self.usage_count,
                "success_count": self.success_count,
                "failure_count": self.failure_count,
                "last_used_at": self.last_used_at,
                "created_at": self.created_at,
                "updated_at": self.updated_at,
                "merged_into": self.merged_into,
            }
        )
        return meta


@dataclass
class MemoryQuery:
    """Snapshot used to retrieve relevant memories."""

    agent: str
    theorem: str = ""
    func: str = ""
    statement: str = ""
    goal_text: str = ""
    step_description: str = ""
    step_expected_tactic: str = ""
    step_expected_state_change: str = ""
    last_error: str = ""
    recent_tactics: tuple[str, ...] = ()
    related_memory_ids: tuple[str, ...] = ()

    def text(self) -> str:
        parts = [
            self.statement,
            self.goal_text,
            self.step_description,
            self.step_expected_tactic,
            self.step_expected_state_change,
            self.last_error,
            "\n".join(self.recent_tactics),
        ]
        # theorem/func are trace metadata only; they intentionally do not drive
        # proof-pattern selection so numbered VC names do not overfit retrieval.
        return "\n\n".join(p.strip() for p in parts if p and p.strip())


@dataclass
class MemorySearchResult:
    """Ranked result produced by retrieval."""

    item: MemoryItem
    relevance: float
    score: float
    reason: str = ""
    include_body: bool = False

