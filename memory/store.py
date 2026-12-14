"""Memory storage facade and confidence bookkeeping for AdaSHiP."""

from __future__ import annotations

import contextlib
import json
import logging
import re
from collections.abc import Iterable, Iterator
from pathlib import Path
from typing import Any

import yaml

from memory.lemma_db import LemmaKnowledgeDB
from memory.models import MEMORY_TYPES, MemoryItem, utc_now

log = logging.getLogger(__name__)

TYPE_DIRS = {
    "proof_pattern": "proof_patterns",
    "failure_pattern": "failure_patterns",
}
PENDING_DIRS = {
    "proof_pattern": "pending/proof_pattern_candidates",
    "failure_pattern": "pending/failure_pattern_candidates",
}


class MemoryStore:
    """Owns global memory storage.

    Proof/failure patterns are Markdown cards; lemma knowledge is delegated to
    SQLite because it can grow much faster.
    """

    def __init__(
        self,
        root: str | Path,
        *,
        initial_confidence: float = 5.0,
    ) -> None:
        self.root = Path(root).expanduser().resolve()
        self.initial_confidence = float(initial_confidence)
        self.root.mkdir(parents=True, exist_ok=True)
        for rel in list(TYPE_DIRS.values()) + list(PENDING_DIRS.values()) + ["indexes"]:
            (self.root / rel).mkdir(parents=True, exist_ok=True)
        self.lemma_db = LemmaKnowledgeDB(
            self.root, initial_confidence=self.initial_confidence
        )
        # Batch/transaction state: while _batch_depth > 0, index rebuilds are
        # deferred and coalesced into a single write_manifest() on exit.
        self._batch_depth = 0
        self._manifest_dirty = False

    @property
    def manifest_path(self) -> Path:
        return self.root / "indexes" / "memory_manifest.json"

    @property
    def confidence_stats_path(self) -> Path:
        return self.root / "indexes" / "confidence_stats.json"

    def list_items(
        self,
        *,
        types: Iterable[str] | None = None,
        include_pending: bool = False,
    ) -> list[MemoryItem]:
        wanted = set(types or MEMORY_TYPES)
        items: list[MemoryItem] = []
        if "lemma_knowledge" in wanted:
            items.extend(self.lemma_db.list_items(include_pending=include_pending))
        for typ in wanted:
            if typ == "lemma_knowledge":
                continue
            dirs = [self.root / TYPE_DIRS.get(typ, typ)]
            if include_pending:
                dirs.append(self.root / PENDING_DIRS.get(typ, "pending"))
            for folder in dirs:
                if not folder.exists():
                    continue
                for path in sorted(folder.rglob("*.md")):
                    item = self.load_path(path)
                    if item is not None and item.type in wanted:
                        items.append(item)
        return items

    def get(self, mem_id: str, *, include_pending: bool = False) -> MemoryItem | None:
        if mem_id.startswith("lemma://"):
            return self.lemma_db.get(mem_id, include_pending=include_pending)
        for item in self.list_items(include_pending=include_pending):
            if item.id == mem_id:
                return item
        return None

    def load_path(self, path: Path) -> MemoryItem | None:
        try:
            text = path.read_text(encoding="utf-8")
        except OSError:
            return None
        meta, body = _split_frontmatter(text)
        typ = str(meta.get("type") or _type_from_path(path)).strip()
        if typ not in MEMORY_TYPES:
            return None
        mem_id = str(meta.get("id") or _id_from_path(typ, path)).strip()
        now = utc_now()
        return MemoryItem(
            id=mem_id,
            type=typ,
            path=path,
            title=str(meta.get("name") or meta.get("title") or path.stem),
            description=str(meta.get("description") or ""),
            body=body.strip(),
            confidence=float(meta.get("confidence", self.initial_confidence) or 0.0),
            status=str(meta.get("status") or "active"),
            review_status=str(meta.get("review_status") or "unreviewed"),
            tags=_as_str_list(meta.get("tags")),
            agents=_as_str_list(meta.get("agents")),
            related_patterns=_as_str_list(meta.get("related_patterns")),
            related_failures=_as_str_list(meta.get("related_failures")),
            related_lemmas=_as_str_list(meta.get("related_lemmas")),
            source_vcs=_as_str_list(meta.get("source_vcs")),
            usage_count=int(meta.get("usage_count") or 0),
            success_count=int(meta.get("success_count") or 0),
            failure_count=int(meta.get("failure_count") or 0),
            last_used_at=meta.get("last_used_at"),
            created_at=str(meta.get("created_at") or now),
            updated_at=str(meta.get("updated_at") or now),
            merged_into=meta.get("merged_into"),
            metadata={
                k: v
                for k, v in meta.items()
                if k
                not in {
                    "id",
                    "type",
                    "name",
                    "title",
                    "description",
                    "confidence",
                    "status",
                    "review_status",
                    "tags",
                    "agents",
                    "related_patterns",
                    "related_failures",
                    "related_lemmas",
                    "source_vcs",
                    "usage_count",
                    "success_count",
                    "failure_count",
                    "last_used_at",
                    "created_at",
                    "updated_at",
                    "merged_into",
                }
            },
        )

    def save(self, item: MemoryItem, *, rebuild_indexes: bool = True) -> Path:
        path = self._save_item_only(item)
        if rebuild_indexes:
            self.write_manifest()
        else:
            self._manifest_dirty = True
        return path

    def save_many(self, items: Iterable[MemoryItem]) -> list[Path]:
        """Persist several cards, rebuilding derived indexes only once."""
        paths = [self._save_item_only(item) for item in items]
        if paths:
            self.write_manifest()
        return paths

    @contextlib.contextmanager
    def batch(self) -> Iterator["MemoryStore"]:
        """Defer manifest/index rebuilds until the outermost batch exits.

        Any ``save``/``create_*``/``record_usage`` call inside the block
        writes its card immediately but postpones the (expensive, full-scan)
        ``write_manifest`` to a single rebuild at block exit.
        """
        self._batch_depth += 1
        try:
            yield self
        finally:
            self._batch_depth -= 1
            if self._batch_depth == 0 and self._manifest_dirty:
                self.write_manifest()

    def _save_item_only(self, item: MemoryItem) -> Path:
        """Write one card to disk without touching derived indexes."""
        if item.type == "lemma_knowledge":
            return self.lemma_db.save(item)
        item.updated_at = utc_now()
        if not item.created_at:
            item.created_at = item.updated_at
        item.confidence = max(0.0, min(10.0, float(item.confidence)))
        path = item.path
        path.parent.mkdir(parents=True, exist_ok=True)
        front = yaml.safe_dump(
            item.to_frontmatter(), sort_keys=False, allow_unicode=True
        ).strip()
        text = f"---\n{front}\n---\n\n{item.body.strip()}\n"
        tmp = path.with_suffix(path.suffix + ".tmp")
        tmp.write_text(text, encoding="utf-8")
        tmp.replace(path)
        return path

    def create_candidate(
        self,
        *,
        typ: str,
        slug: str,
        title: str,
        description: str,
        body: str,
        metadata: dict[str, Any] | None = None,
        confidence: float | None = None,
    ) -> Path:
        if typ not in MEMORY_TYPES:
            raise ValueError(f"unknown memory type: {typ}")
        if typ == "lemma_knowledge":
            path = self.lemma_db.create_candidate(
                slug=slug,
                title=title,
                description=description,
                body=body,
                metadata=metadata,
                confidence=confidence,
            )
            self.write_manifest()
            return path
        # Candidates go live immediately instead of waiting in a pending
        # quarantine: the manual review step never ran in practice, which left
        # every auto-extracted card invisible to retrieval. Quality is
        # self-regulated by record_usage confidence dynamics (failures demote
        # to dormant/archived) plus the maintenance dedup pass.
        folder = self.root / TYPE_DIRS[typ]
        path = folder / f"{_safe_slug(slug)}.md"
        base = path
        i = 2
        while path.exists():
            path = base.with_name(f"{base.stem}_{i}{base.suffix}")
            i += 1
        now = utc_now()
        metadata = dict(metadata or {})
        item = MemoryItem(
            id=f"{typ.split('_')[0]}://{path.stem}",
            type=typ,
            path=path,
            title=title,
            description=description,
            body=body,
            confidence=confidence
            if confidence is not None
            else self.initial_confidence,
            status="active",
            review_status="auto_approved",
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
        return self.save(item)

    def create_memory(
        self,
        *,
        typ: str,
        slug: str,
        title: str,
        description: str,
        body: str,
        metadata: dict[str, Any] | None = None,
        confidence: float | None = None,
        review_status: str = "reviewed",
    ) -> Path:
        """Create an active, reviewed memory card."""
        if typ not in MEMORY_TYPES:
            raise ValueError(f"unknown memory type: {typ}")
        if typ == "lemma_knowledge":
            path = self.lemma_db.create_memory(
                slug=slug,
                title=title,
                description=description,
                body=body,
                metadata=metadata,
                confidence=confidence,
                review_status=review_status,
            )
            self.write_manifest()
            return path
        folder = self.root / TYPE_DIRS[typ]
        path = folder / f"{_safe_slug(slug)}.md"
        now = utc_now()
        metadata = dict(metadata or {})
        item = MemoryItem(
            id=f"{typ.split('_')[0]}://{path.stem}",
            type=typ,
            path=path,
            title=title,
            description=description,
            body=body,
            confidence=confidence
            if confidence is not None
            else self.initial_confidence,
            status="active",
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
        return self.save(item)

    def validate_item(self, item: MemoryItem) -> list[str]:
        """Return human-readable schema/content warnings for a memory card."""
        warnings: list[str] = []
        required_by_type = {
            "proof_pattern": ["证明路线", "Step"],
            "failure_pattern": ["错误", "Attempt"],
            "lemma_knowledge": ["Lemma statement", "用途"],
        }
        for needle in required_by_type.get(item.type, []):
            if needle not in item.body:
                warnings.append(f"missing section/content marker: {needle}")
        if item.type == "proof_pattern" and not (
            item.related_failures or "failure://" in item.body
        ):
            warnings.append("proof_pattern has no related failure references")
        if item.type == "lemma_knowledge" and "Check" not in item.body:
            warnings.append("lemma_knowledge does not remind agent to Check lemma")
        return warnings

    def promote_candidate(
        self,
        mem_id: str,
        *,
        confidence: float | None = None,
        review_status: str = "reviewed",
    ) -> Path | None:
        """Move a pending candidate into its active memory directory."""
        if mem_id.startswith("lemma://"):
            saved = self.lemma_db.promote_candidate(
                mem_id, confidence=confidence, review_status=review_status
            )
            if saved is not None:
                self.write_manifest()
            return saved
        item = self.get(mem_id, include_pending=True)
        if item is None or item.status != "pending":
            return None
        target_dir = self.root / TYPE_DIRS[item.type]
        target = target_dir / item.path.name
        i = 2
        while target.exists():
            target = target_dir / f"{item.path.stem}_{i}{item.path.suffix}"
            i += 1
        old_path = item.path
        item.path = target
        item.status = "active"
        item.review_status = review_status
        if confidence is not None:
            item.confidence = confidence
        elif item.confidence < 7.0:
            item.confidence = 7.0
        saved = self.save(item)
        try:
            old_path.unlink()
        except OSError:
            pass
        return saved

    def reject_candidate(self, mem_id: str, *, reason: str = "") -> Path | None:
        if mem_id.startswith("lemma://"):
            saved = self.lemma_db.reject_candidate(mem_id, reason=reason)
            if saved is not None:
                self.write_manifest()
            return saved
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
        ids = list(ids)
        lemma_ids = [mem_id for mem_id in ids if mem_id.startswith("lemma://")]
        if lemma_ids:
            self.lemma_db.record_usage(lemma_ids, outcome=outcome, delta=delta)
        items = {
            item.id: item
            for item in self.list_items(
                types=["proof_pattern", "failure_pattern"], include_pending=True
            )
        }
        changed: list[MemoryItem] = []
        for mem_id in ids:
            if mem_id.startswith("lemma://"):
                continue
            item = items.get(mem_id)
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
            changed.append(item)
        if changed:
            self.save_many(changed)
        elif lemma_ids:
            self.write_manifest()

    def decay_unused(self, *, delta: float = 0.2) -> None:
        changed: list[MemoryItem] = []
        for item in self.list_items(types=["proof_pattern", "failure_pattern"], include_pending=False):
            if item.usage_count > 0:
                continue
            old_confidence, old_status = item.confidence, item.status
            item.confidence = max(0.0, item.confidence - delta)
            if item.confidence < 2.0:
                item.status = "archived"
            elif item.confidence < 5.0 and item.status == "active":
                item.status = "dormant"
            if item.confidence != old_confidence or item.status != old_status:
                changed.append(item)
        if changed:
            self.save_many(changed)

    def write_manifest(self) -> None:
        if self._batch_depth > 0:
            # Inside a batch: coalesce into one rebuild at batch exit.
            self._manifest_dirty = True
            return
        self._manifest_dirty = False
        manifest = []
        for item in self.list_items(include_pending=True):
            manifest.append(
                {
                    "id": item.id,
                    "type": item.type,
                    "path": _display_path(self.root, item.path),
                    "confidence": item.confidence,
                    "status": item.status,
                    "review_status": item.review_status,
                    "usage_count": item.usage_count,
                    "updated_at": item.updated_at,
                    "merged_into": item.merged_into,
                }
            )
        self.manifest_path.write_text(
            json.dumps({"memories": manifest}, ensure_ascii=False, indent=2),
            encoding="utf-8",
        )
        self._write_confidence_stats(manifest)
        self._write_human_index(manifest)

    def _write_confidence_stats(self, manifest: list[dict[str, Any]]) -> None:
        by_type: dict[str, dict[str, Any]] = {}
        for row in manifest:
            typ = str(row.get("type") or "")
            bucket = by_type.setdefault(
                typ,
                {
                    "count": 0,
                    "active": 0,
                    "dormant": 0,
                    "archived": 0,
                    "pending": 0,
                    "merged": 0,
                    "confidence_sum": 0.0,
                },
            )
            bucket["count"] += 1
            status = str(row.get("status") or "")
            if status in bucket:
                bucket[status] += 1
            if row.get("merged_into"):
                bucket["merged"] += 1
            bucket["confidence_sum"] += float(row.get("confidence") or 0.0)
        for bucket in by_type.values():
            count = bucket["count"] or 1
            bucket["average_confidence"] = round(bucket["confidence_sum"] / count, 3)
            del bucket["confidence_sum"]
        self.confidence_stats_path.write_text(
            json.dumps({"by_type": by_type}, ensure_ascii=False, indent=2),
            encoding="utf-8",
        )

    def _write_human_index(self, manifest: list[dict[str, Any]]) -> None:
        lines = [
            "# Prover Memory Index",
            "",
            "该索引由 AdaSHiP 自动维护。`proof_patterns/` 与 `failure_patterns/` 是可审查的 Markdown memory；`lemma_knowledge` 存储在 SQLite/FTS 数据库中。",
        ]
        by_type: dict[str, list[dict[str, Any]]] = {}
        for row in manifest:
            by_type.setdefault(str(row.get("type")), []).append(row)
        for typ in ("proof_pattern", "failure_pattern", "lemma_knowledge"):
            lines.extend(["", f"## {typ}", ""])
            rows = by_type.get(typ) or []
            if not rows:
                lines.append("_暂无_")
                continue
            for row in sorted(rows, key=lambda r: str(r.get("id"))):
                path = str(row.get("path") or "")
                lines.append(
                    f"- [{row.get('id')}]({path}) — confidence={row.get('confidence')}, status={row.get('status')}"
                )
        (self.root / "MEMORY.md").write_text("\n".join(lines) + "\n", encoding="utf-8")


def _split_frontmatter(text: str) -> tuple[dict[str, Any], str]:
    m = re.match(r"^---\n(.*?)\n---\n?(.*)$", text, re.S)
    if not m:
        return {}, text
    try:
        meta = yaml.safe_load(m.group(1)) or {}
    except yaml.YAMLError:
        meta = {}
    return meta, m.group(2)


def _display_path(root: Path, path: Path) -> str:
    try:
        return str(path.relative_to(root))
    except ValueError:
        return str(path)


def _type_from_path(path: Path) -> str:
    parts = set(path.parts)
    for typ, rel in TYPE_DIRS.items():
        if rel in parts:
            return typ
    for typ, rel in PENDING_DIRS.items():
        if rel.split("/")[-1] in parts:
            return typ
    return ""


def _id_from_path(typ: str, path: Path) -> str:
    prefix = {
        "proof_pattern": "proof",
        "failure_pattern": "failure",
        "lemma_knowledge": "lemma",
    }.get(typ, typ)
    return f"{prefix}://{path.stem}"


def _as_str_list(value: Any) -> list[str]:
    if value is None:
        return []
    if isinstance(value, str):
        return [value] if value else []
    if isinstance(value, Iterable):
        return [str(v) for v in value if str(v)]
    return [str(value)]


_SAFE_RE = re.compile(r"[^A-Za-z0-9._-]+")


def _safe_slug(text: str) -> str:
    slug = _SAFE_RE.sub("_", (text or "").strip()).strip("._-")
    return slug or "memory"

