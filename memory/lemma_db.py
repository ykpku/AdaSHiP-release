"""SQLite-backed storage for high-volume lemma knowledge."""

from __future__ import annotations

import json
import sqlite3
from collections.abc import Iterable
from pathlib import Path
from typing import Any

from memory.models import MemoryItem, utc_now


class LemmaKnowledgeDB:
    """Stores lemma_knowledge memories in SQLite + FTS5.

    Proof and failure patterns stay Markdown-backed because they are curated,
    human-readable cards. Lemma knowledge can grow quickly, so it lives in a
    structured database while still exposing the same MemoryItem interface.
    """

    def __init__(self, root: str | Path, *, initial_confidence: float = 5.0) -> None:
        self.root = Path(root).expanduser().resolve()
        self.path = self.root / "lemma_knowledge.sqlite3"
        self.initial_confidence = float(initial_confidence)
        self.root.mkdir(parents=True, exist_ok=True)
        self._init_schema()

    def list_items(self, *, include_pending: bool = False) -> list[MemoryItem]:
        statuses = ("active", "dormant", "archived", "merged")
        if include_pending:
            statuses = statuses + ("pending",)
        placeholders = ",".join("?" for _ in statuses)
        rows = self._fetchall(
            f"SELECT * FROM lemma_knowledge WHERE status IN ({placeholders}) ORDER BY id",
            statuses,
        )
        return [self._row_to_item(row) for row in rows]

    def get(self, mem_id: str, *, include_pending: bool = False) -> MemoryItem | None:
        row = self._fetchone("SELECT * FROM lemma_knowledge WHERE id = ?", (mem_id,))
        if row is None:
            return None
        item = self._row_to_item(row)
        if item.status == "pending" and not include_pending:
            return None
        return item

    def search(self, text: str, *, limit: int = 20, include_pending: bool = False) -> list[MemoryItem]:
        query = _fts_query(text)
        if not query:
            return []
        statuses = ["active", "dormant"]
        if include_pending:
            statuses.append("pending")
        placeholders = ",".join("?" for _ in statuses)
        rows = self._fetchall(
            f"""
            SELECT lk.*
            FROM lemma_knowledge_fts fts
            JOIN lemma_knowledge lk ON lk.id = fts.id
            WHERE lemma_knowledge_fts MATCH ?
              AND lk.status IN ({placeholders})
            ORDER BY bm25(lemma_knowledge_fts), lk.confidence DESC
            LIMIT ?
            """,
            (query, *statuses, int(limit)),
        )
        return [self._row_to_item(row) for row in rows]

    def create_candidate(
        self,
        *,
        slug: str,
        title: str,
        description: str,
        body: str,
        metadata: dict[str, Any] | None = None,
        confidence: float | None = None,
    ) -> Path:
        # Lemma knowledge bypasses the human-review quarantine: entries are
        # factual library knowledge, so they go live immediately. Quality is
        # self-regulated by record_usage confidence dynamics (failures demote
        # to dormant/archived) instead of a manual promote step that, in
        # practice, never ran and left the whole DB invisible to retrieval.
        item = self._new_item(
            slug=slug,
            title=title,
            description=description,
            body=body,
            metadata=metadata,
            confidence=confidence,
            status="active",
            review_status="auto_approved",
        )
        self.save(item)
        return self.path

    def create_memory(
        self,
        *,
        slug: str,
        title: str,
        description: str,
        body: str,
        metadata: dict[str, Any] | None = None,
        confidence: float | None = None,
        review_status: str = "reviewed",
    ) -> Path:
        item = self._new_item(
            slug=slug,
            title=title,
            description=description,
            body=body,
            metadata=metadata,
            confidence=confidence,
            status="active",
            review_status=review_status,
        )
        self.save(item)
        return self.path

    def save(self, item: MemoryItem) -> Path:
        now = utc_now()
        item.updated_at = now
        if not item.created_at:
            item.created_at = now
        item.confidence = max(0.0, min(10.0, float(item.confidence)))
        payload = (
            item.id,
            item.title,
            item.description,
            item.body,
            item.confidence,
            item.status,
            item.review_status,
            _dump(item.tags),
            _dump(item.agents),
            _dump(item.related_patterns),
            _dump(item.related_failures),
            _dump(item.related_lemmas),
            _dump(item.source_vcs),
            item.usage_count,
            item.success_count,
            item.failure_count,
            item.last_used_at,
            item.created_at,
            item.updated_at,
            item.merged_into,
            _dump(item.metadata),
        )
        with self._connect() as conn:
            conn.execute(
                """
                INSERT INTO lemma_knowledge (
                    id, title, description, body, confidence, status, review_status,
                    tags, agents, related_patterns, related_failures, related_lemmas,
                    source_vcs, usage_count, success_count, failure_count,
                    last_used_at, created_at, updated_at, merged_into, metadata
                )
                VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
                ON CONFLICT(id) DO UPDATE SET
                    title=excluded.title,
                    description=excluded.description,
                    body=excluded.body,
                    confidence=excluded.confidence,
                    status=excluded.status,
                    review_status=excluded.review_status,
                    tags=excluded.tags,
                    agents=excluded.agents,
                    related_patterns=excluded.related_patterns,
                    related_failures=excluded.related_failures,
                    related_lemmas=excluded.related_lemmas,
                    source_vcs=excluded.source_vcs,
                    usage_count=excluded.usage_count,
                    success_count=excluded.success_count,
                    failure_count=excluded.failure_count,
                    last_used_at=excluded.last_used_at,
                    created_at=excluded.created_at,
                    updated_at=excluded.updated_at,
                    merged_into=excluded.merged_into,
                    metadata=excluded.metadata
                """,
                payload,
            )
            conn.execute("DELETE FROM lemma_knowledge_fts WHERE id = ?", (item.id,))
            conn.execute(
                """
                INSERT INTO lemma_knowledge_fts(id, title, description, body, tags)
                VALUES (?, ?, ?, ?, ?)
                """,
                (item.id, item.title, item.description, item.body, " ".join(item.tags)),
            )
        return self.path

    def promote_candidate(
        self,
        mem_id: str,
        *,
        confidence: float | None = None,
        review_status: str = "reviewed",
    ) -> Path | None:
        item = self.get(mem_id, include_pending=True)
        if item is None or item.status != "pending":
            return None
        item.status = "active"
        item.review_status = review_status
        item.confidence = confidence if confidence is not None else max(item.confidence, 7.0)
        return self.save(item)

    def reject_candidate(self, mem_id: str, *, reason: str = "") -> Path | None:
        item = self.get(mem_id, include_pending=True)
        if item is None or item.status != "pending":
            return None
        item.status = "archived"
        item.review_status = "rejected"
        if reason:
            item.metadata["reject_reason"] = reason
        return self.save(item)

    def record_usage(
        self,
        ids: Iterable[str],
        *,
        outcome: str = "used",
        delta: float | None = None,
    ) -> None:
        for mem_id in ids:
            item = self.get(mem_id, include_pending=True)
            if item is None:
                continue
            item.usage_count += 1
            item.last_used_at = utc_now()
            if outcome == "success":
                item.success_count += 1
                item.confidence += 0.5 if delta is None else delta
            elif outcome == "failure":
                item.failure_count += 1
                item.confidence -= 0.8 if delta is None else abs(delta)
            elif delta is not None:
                item.confidence += delta
            if item.confidence < 2.0:
                item.status = "archived"
            elif item.confidence < 5.0 and item.status == "active":
                item.status = "dormant"
            elif item.confidence >= 5.0 and item.status == "dormant":
                item.status = "active"
            self.save(item)

    def _new_item(
        self,
        *,
        slug: str,
        title: str,
        description: str,
        body: str,
        metadata: dict[str, Any] | None,
        confidence: float | None,
        status: str,
        review_status: str,
    ) -> MemoryItem:
        metadata = dict(metadata or {})
        mem_id = _unique_id(self, f"lemma://{_safe_slug(slug)}")
        now = utc_now()
        return MemoryItem(
            id=mem_id,
            type="lemma_knowledge",
            path=self.path,
            title=title,
            description=description,
            body=body,
            confidence=confidence if confidence is not None else self.initial_confidence,
            status=status,
            review_status=review_status,
            created_at=now,
            updated_at=now,
            agents=_as_str_list(metadata.pop("agents", [])),
            tags=_as_str_list(metadata.pop("tags", [])),
            related_patterns=_as_str_list(metadata.pop("related_patterns", [])),
            related_failures=_as_str_list(metadata.pop("related_failures", [])),
            related_lemmas=_as_str_list(metadata.pop("related_lemmas", [])),
            source_vcs=_as_str_list(metadata.pop("source_vcs", [])),
            metadata=metadata,
        )

    def _row_to_item(self, row: sqlite3.Row) -> MemoryItem:
        return MemoryItem(
            id=str(row["id"]),
            type="lemma_knowledge",
            path=self.path,
            title=str(row["title"] or ""),
            description=str(row["description"] or ""),
            body=str(row["body"] or ""),
            confidence=float(row["confidence"] or self.initial_confidence),
            status=str(row["status"] or "active"),
            review_status=str(row["review_status"] or "unreviewed"),
            tags=_loads_list(row["tags"]),
            agents=_loads_list(row["agents"]),
            related_patterns=_loads_list(row["related_patterns"]),
            related_failures=_loads_list(row["related_failures"]),
            related_lemmas=_loads_list(row["related_lemmas"]),
            source_vcs=_loads_list(row["source_vcs"]),
            usage_count=int(row["usage_count"] or 0),
            success_count=int(row["success_count"] or 0),
            failure_count=int(row["failure_count"] or 0),
            last_used_at=row["last_used_at"],
            created_at=str(row["created_at"] or ""),
            updated_at=str(row["updated_at"] or ""),
            merged_into=row["merged_into"],
            metadata=_loads_dict(row["metadata"]),
        )

    def _init_schema(self) -> None:
        with self._connect() as conn:
            conn.execute(
                """
                CREATE TABLE IF NOT EXISTS lemma_knowledge (
                    id TEXT PRIMARY KEY,
                    title TEXT NOT NULL DEFAULT '',
                    description TEXT NOT NULL DEFAULT '',
                    body TEXT NOT NULL DEFAULT '',
                    confidence REAL NOT NULL DEFAULT 5.0,
                    status TEXT NOT NULL DEFAULT 'active',
                    review_status TEXT NOT NULL DEFAULT 'unreviewed',
                    tags TEXT NOT NULL DEFAULT '[]',
                    agents TEXT NOT NULL DEFAULT '[]',
                    related_patterns TEXT NOT NULL DEFAULT '[]',
                    related_failures TEXT NOT NULL DEFAULT '[]',
                    related_lemmas TEXT NOT NULL DEFAULT '[]',
                    source_vcs TEXT NOT NULL DEFAULT '[]',
                    usage_count INTEGER NOT NULL DEFAULT 0,
                    success_count INTEGER NOT NULL DEFAULT 0,
                    failure_count INTEGER NOT NULL DEFAULT 0,
                    last_used_at TEXT,
                    created_at TEXT NOT NULL DEFAULT '',
                    updated_at TEXT NOT NULL DEFAULT '',
                    merged_into TEXT,
                    metadata TEXT NOT NULL DEFAULT '{}'
                )
                """
            )
            conn.execute(
                """
                CREATE VIRTUAL TABLE IF NOT EXISTS lemma_knowledge_fts
                USING fts5(id UNINDEXED, title, description, body, tags)
                """
            )

    def _connect(self) -> sqlite3.Connection:
        conn = sqlite3.connect(self.path)
        conn.row_factory = sqlite3.Row
        return conn

    def _fetchone(self, sql: str, params: tuple[Any, ...]) -> sqlite3.Row | None:
        with self._connect() as conn:
            return conn.execute(sql, params).fetchone()

    def _fetchall(self, sql: str, params: tuple[Any, ...]) -> list[sqlite3.Row]:
        with self._connect() as conn:
            return list(conn.execute(sql, params).fetchall())


def _unique_id(db: LemmaKnowledgeDB, base: str) -> str:
    mem_id = base
    i = 2
    while db.get(mem_id, include_pending=True) is not None:
        mem_id = f"{base}_{i}"
        i += 1
    return mem_id


def _dump(value: Any) -> str:
    return json.dumps(value, ensure_ascii=False)


def _loads_list(value: Any) -> list[str]:
    try:
        loaded = json.loads(value or "[]")
    except (TypeError, json.JSONDecodeError):
        return []
    if isinstance(loaded, list):
        return [str(v) for v in loaded if str(v)]
    return [str(loaded)] if loaded else []


def _loads_dict(value: Any) -> dict[str, Any]:
    try:
        loaded = json.loads(value or "{}")
    except (TypeError, json.JSONDecodeError):
        return {}
    return loaded if isinstance(loaded, dict) else {}


def _as_str_list(value: Any) -> list[str]:
    if value is None:
        return []
    if isinstance(value, str):
        return [value] if value else []
    if isinstance(value, Iterable):
        return [str(v) for v in value if str(v)]
    return [str(value)]


_SAFE_CHARS = set("abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789._-")


def _safe_slug(text: str) -> str:
    slug = "".join(ch if ch in _SAFE_CHARS else "_" for ch in (text or "").strip())
    return slug.strip("._-") or "lemma"


def _fts_query(text: str) -> str:
    terms = []
    for raw in text.replace("'", " ").split():
        token = "".join(ch for ch in raw if ch.isalnum() or ch == "_")
        if len(token) >= 2 and token.lower() not in {"the", "and", "lemma", "proof"}:
            terms.append(token)
        if len(terms) >= 12:
            break
    return " OR ".join(f'"{term}"' for term in terms)
