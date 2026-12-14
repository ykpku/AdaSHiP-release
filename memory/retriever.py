"""Retrieval, ranking, and attachment rendering for prover memory."""

from __future__ import annotations

import json
import logging
import re
from pathlib import Path
from typing import Iterable

from memory.models import MemoryItem, MemoryQuery, MemorySearchResult, utc_now
from memory.store import MemoryStore

log = logging.getLogger(__name__)

try:  # Chroma is optional in the project.
    import chromadb
    from chromadb.config import Settings
except Exception:  # pragma: no cover - depends on optional dependency
    chromadb = None
    Settings = None


def _silence_chroma_onnx_warning(enabled: bool = True) -> None:
    """Mute chromadb's default-embedding ONNX provider chatter.

    chromadb's default embedding function (all-MiniLM-L6-v2) logs
    ``WARNING: No ONNX providers provided, defaulting to available providers:
    [...]`` on first use. We deliberately do *not* pass a custom embedding
    function to silence it (that changes the collection's recorded EF name from
    ``default`` to ``onnx_mini_lm_l6_v2`` and makes chromadb reject every
    pre-existing persisted collection with an "embedding function conflict").
    Instead we just raise the level of the one noisy logger; the default EF and
    on-disk collections stay byte-for-byte compatible.

    Controlled by ``logging.mute_onnx_provider_warning`` in config. When
    ``enabled`` is False this is a no-op and the warning is shown as usual; no
    other logging is affected either way.
    """
    if not enabled:
        return
    logging.getLogger(
        "chromadb.utils.embedding_functions.onnx_mini_lm_l6_v2"
    ).setLevel(logging.ERROR)


class MemoryRetriever:
    """Ranks memory cards with relevance + confidence."""

    def __init__(
        self,
        store: MemoryStore,
        *,
        chroma_persist_dir: str = "",
        chroma_collection: str = "coq_proofs",
        max_attachment_chars: int = 16000,
        mute_onnx_provider_warning: bool = True,
    ) -> None:
        self.store = store
        self.max_attachment_chars = max_attachment_chars
        self._collection = None
        self._chroma_ok = False
        self._persist_dir = ""
        if chromadb is not None and chroma_persist_dir:
            try:
                persist_dir = str(Path(chroma_persist_dir).expanduser())
                Path(persist_dir).mkdir(parents=True, exist_ok=True)
                self._persist_dir = persist_dir
                client = chromadb.PersistentClient(
                    path=persist_dir,
                    settings=Settings(anonymized_telemetry=False),
                )
                _silence_chroma_onnx_warning(mute_onnx_provider_warning)
                self._collection = client.get_or_create_collection(
                    name=chroma_collection,
                    metadata={"hnsw:space": "cosine"},
                )
                self._chroma_ok = True
            except Exception:
                log.debug("memory Chroma initialisation failed", exc_info=True)

    def index_lemma_knowledge(self, *, full: bool = False) -> int:
        """Upsert lemma memory cards into the configured Chroma collection.

        Incremental by default: only lemmas whose ``updated_at`` is at or past
        the persisted watermark are (re-)embedded. Pass ``full=True`` (or wipe
        the persist dir) to rebuild everything, e.g. after index corruption.
        Returns the number of upserted chunks.
        """
        if not self._chroma_ok or self._collection is None:
            return 0
        watermark = "" if full else self._read_index_watermark()
        if watermark:
            try:
                if self._collection.count() == 0:
                    # Watermark survived but the index is empty/corrupt:
                    # fall back to a full rebuild.
                    watermark = ""
            except Exception:
                watermark = ""
        lemma_items = self.store.list_items(types=["lemma_knowledge"], include_pending=True)
        if not lemma_items:
            return 0
        ids: list[str] = []
        docs: list[str] = []
        metas: list[dict] = []
        max_updated = watermark
        now = utc_now()
        for item in lemma_items:
            if not item.is_active_for_retrieval and item.status != "pending":
                continue
            # Entries stamped in the *current* second never advance the
            # watermark: a concurrent save in this same second could otherwise
            # be skipped forever. They are simply re-upserted (idempotent) on
            # the next pass, after which their timestamp is safely in the past.
            if item.updated_at and now > item.updated_at > max_updated:
                max_updated = item.updated_at
            if watermark and item.updated_at and item.updated_at <= watermark:
                continue
            for idx, (section, text) in enumerate(_lemma_chunks(item)):
                ids.append("memory:" + item.id.replace("://", ":") + f":{idx}")
                docs.append(text)
                metas.append(
                    {
                        "source": str(item.path),
                        "type": "lemma_knowledge",
                        "memory_id": item.id,
                        "section": section,
                        "confidence": float(item.confidence),
                    }
                )
        if ids:
            self._collection.upsert(ids=ids, documents=docs, metadatas=metas)
        self._write_index_watermark(max_updated)
        return len(ids)

    def _watermark_path(self) -> Path | None:
        if not self._persist_dir:
            return None
        return Path(self._persist_dir) / "lemma_index_watermark.json"

    def _read_index_watermark(self) -> str:
        path = self._watermark_path()
        if path is None or not path.exists():
            return ""
        try:
            data = json.loads(path.read_text(encoding="utf-8"))
            return str(data.get("updated_at") or "")
        except (OSError, json.JSONDecodeError):
            return ""

    def _write_index_watermark(self, updated_at: str) -> None:
        path = self._watermark_path()
        if path is None or not updated_at:
            return
        try:
            path.write_text(
                json.dumps({"updated_at": updated_at}), encoding="utf-8"
            )
        except OSError:
            log.debug("failed to persist lemma index watermark", exc_info=True)

    def search(
        self,
        query: MemoryQuery,
        *,
        limit_by_type: dict[str, int] | None = None,
    ) -> list[MemorySearchResult]:
        limit_by_type = limit_by_type or _limits_for_agent(query.agent)
        text = query.text()
        if not text:
            return []

        forced_ids = set(query.related_memory_ids)
        items = [
            item
            for item in self.store.list_items(
                types=["proof_pattern", "failure_pattern"], include_pending=False
            )
            if item.is_active_for_retrieval
        ]
        lemma_items = self.store.lemma_db.search(text, limit=24, include_pending=False)
        by_id = {item.id: item for item in items + lemma_items}
        for mem_id in forced_ids:
            if mem_id.startswith("lemma://") and mem_id not in by_id:
                item = self.store.get(mem_id, include_pending=False)
                if item is not None and item.is_active_for_retrieval:
                    by_id[item.id] = item
        items = list(by_id.values())
        chroma_relevance = self._lemma_chroma_scores(text, n_results=12)

        ranked: list[MemorySearchResult] = []
        for item in items:
            if item.type not in limit_by_type and item.id not in forced_ids:
                continue
            relevance = _lexical_relevance(text, item)
            if item.id in chroma_relevance:
                relevance = max(relevance, chroma_relevance[item.id])
            if item.id in forced_ids:
                relevance = max(relevance, 0.95)
            if relevance <= 0.0:
                continue
            confidence = max(0.0, min(10.0, item.confidence)) / 10.0
            recency_bonus = 0.04 if item.last_used_at else 0.0
            score = 0.65 * relevance + 0.25 * confidence + 0.10 * recency_bonus
            ranked.append(
                MemorySearchResult(
                    item=item,
                    relevance=relevance,
                    score=score,
                    reason=_reason_for_match(query, item, relevance),
                    include_body=item.id in forced_ids,
                )
            )

        by_type: dict[str, list[MemorySearchResult]] = {}
        for res in sorted(ranked, key=lambda r: (-r.score, -r.item.confidence, r.item.id)):
            by_type.setdefault(res.item.type, []).append(res)

        final: list[MemorySearchResult] = []
        for typ, bucket in by_type.items():
            keep = limit_by_type.get(typ, 0)
            final.extend(bucket[:keep])
        final.sort(key=lambda r: (-r.score, r.item.type, r.item.id))
        return final

    def results_for_ids(self, ids: Iterable[str]) -> list[MemorySearchResult]:
        """Return explicit memory references as high-confidence results."""
        out: list[MemorySearchResult] = []
        seen: set[str] = set()
        for mem_id in ids:
            if not mem_id or mem_id in seen:
                continue
            seen.add(mem_id)
            item = self.store.get(mem_id, include_pending=False)
            if item is None or not item.is_active_for_retrieval:
                continue
            out.append(
                MemorySearchResult(
                    item=item,
                    relevance=1.0,
                    score=1.0,
                    reason="explicit step/reference memory",
                    include_body=True,
                )
            )
        return out

    def render_attachment(
        self,
        results: Iterable[MemorySearchResult],
        *,
        agent: str,
        full_ids: Iterable[str] = (),
    ) -> str:
        full_set = set(full_ids)
        results = list(results)
        if full_ids:
            by_id = {r.item.id: r for r in results}
            for res in self.results_for_ids(full_ids):
                if res.item.id not in by_id:
                    results.append(res)
                    by_id[res.item.id] = res
        if not results:
            return ""
        lines = [
            "## Relevant Memories",
            "",
            "这些 memory 是长期证明经验。使用前仍以当前 Rocq/Coq 状态和 `Check`/`Search` 结果为准。",
        ]
        for res in results:
            item = res.item
            lines.extend(
                [
                    "",
                    f"### {item.id}",
                    f"- type: `{item.type}`",
                    f"- confidence: {item.confidence:.1f}/10",
                    f"- score: {res.score:.3f}",
                    f"- reason: {res.reason}",
                    f"- summary: {item.summary}",
                ]
            )
            include_body = res.include_body or item.id in full_set or _should_include_body(agent, item)
            if include_body:
                body = _clip(_body_for_agent(agent, item), self.max_attachment_chars)
                if body:
                    lines.extend(["", body])
        return "\n".join(lines).strip()

    def _lemma_chroma_scores(self, query: str, *, n_results: int) -> dict[str, float]:
        if not self._chroma_ok or self._collection is None:
            return {}
        try:
            result = self._collection.query(
                query_texts=[query],
                n_results=n_results,
                where={"type": "lemma_knowledge"},
                include=["metadatas", "distances"],
            )
        except Exception:
            log.debug("memory Chroma query failed", exc_info=True)
            return {}
        scores: dict[str, float] = {}
        metas = (result.get("metadatas") or [[]])[0]
        dists = (result.get("distances") or [[]])[0]
        for meta, dist in zip(metas, dists):
            mem_id = (meta or {}).get("memory_id")
            if not mem_id:
                continue
            # Chroma cosine distance is smaller-is-better. Convert to [0, 1].
            try:
                relevance = max(0.0, min(1.0, 1.0 - float(dist)))
            except (TypeError, ValueError):
                relevance = 0.0
            scores[mem_id] = max(scores.get(mem_id, 0.0), relevance)
        return scores


def _limits_for_agent(agent: str) -> dict[str, int]:
    if agent == "idea-plan":
        return {"proof_pattern": 3, "lemma_knowledge": 5, "failure_pattern": 2}
    if agent == "idea-judge":
        return {"proof_pattern": 1, "failure_pattern": 3, "lemma_knowledge": 2}
    if agent == "prove":
        return {"proof_pattern": 1, "failure_pattern": 5, "lemma_knowledge": 5}
    return {"proof_pattern": 2, "failure_pattern": 2, "lemma_knowledge": 3}


def _item_search_text(item: MemoryItem) -> str:
    fields = [
        item.title,
        item.description,
        " ".join(item.tags),
        " ".join(item.related_lemmas),
        " ".join(item.related_failures),
        item.body,
    ]
    # source_vcs intentionally excluded from search text to avoid VC-name
    # similarity dominating proof-pattern selection.
    return "\n\n".join(f for f in fields if f)


def _lexical_relevance(query: str, item: MemoryItem) -> float:
    q_terms = _terms(query)
    if not q_terms:
        return 0.0
    hay = _item_search_text(item).lower()
    matches = 0.0
    weighted = 0.0
    for term in q_terms:
        if term in hay:
            matches += 1.0
            weighted += 2.0 if term in " ".join(item.tags).lower() else 1.0
    base = matches / max(len(q_terms), 1)
    density = min(weighted / max(len(q_terms), 1), 1.0)
    if item.type == "failure_pattern":
        for sig in _error_signatures(item):
            if sig and sig.lower() in query.lower():
                density = max(density, 0.9)
    return max(base, density)


def _terms(text: str) -> list[str]:
    raw = re.findall(r"[A-Za-z_][A-Za-z0-9_']+|[一-龥]{2,}", text)
    stop = {
        "theorem",
        "lemma",
        "proof",
        "goal",
        "with",
        "from",
        "forall",
        "Prop",
        "Type",
        "fun",
        "intros",
        "apply",
    }
    out: list[str] = []
    for t in raw:
        s = t.strip()
        if len(s) < 2 or s in stop:
            continue
        low = s.lower()
        if low not in out:
            out.append(low)
    return out[:80]


def _error_signatures(item: MemoryItem) -> list[str]:
    sigs = item.metadata.get("error_signatures")
    if isinstance(sigs, list):
        return [str(s) for s in sigs]
    if isinstance(sigs, str):
        return [sigs]
    return []


def _reason_for_match(query: MemoryQuery, item: MemoryItem, relevance: float) -> str:
    if item.id in set(query.related_memory_ids):
        return "explicitly referenced by selected memory/step"
    if item.type == "failure_pattern" and query.last_error:
        return "matches current error/proof-state context"
    if item.type == "proof_pattern":
        return "matches current theorem/proof-state shape"
    if item.type == "lemma_knowledge":
        return "matches current goal or lemma-use context"
    return f"relevance={relevance:.2f}"


def _should_include_body(agent: str, item: MemoryItem) -> bool:
    if agent == "prove" and item.type in {"failure_pattern", "lemma_knowledge"}:
        return True
    if agent == "idea-plan" and item.type == "proof_pattern":
        return True
    if agent == "idea-judge" and item.type == "failure_pattern":
        return True
    return False


def _body_for_agent(agent: str, item: MemoryItem) -> str:
    if agent == "prove" and item.type == "proof_pattern":
        return _extract_sections(item.body, ["Step", "推荐", "难点", "failure"])
    if agent == "idea-plan" and item.type == "failure_pattern":
        return item.summary
    return item.body


_MEMORY_REF_RE = re.compile(r"\b(?:proof|failure|lemma)://[A-Za-z0-9._-]+")


def referenced_memory_ids(item: MemoryItem) -> list[str]:
    refs: list[str] = []
    for ref in (
        list(item.related_patterns)
        + list(item.related_failures)
        + list(item.related_lemmas)
        + _MEMORY_REF_RE.findall(item.body)
    ):
        if ref not in refs:
            refs.append(ref)
    return refs


def _lemma_chunks(item: MemoryItem) -> list[tuple[str, str]]:
    chunks: list[tuple[str, str]] = []
    sections = re.split(r"(?=^##\s+)", item.body, flags=re.M)
    for section in sections:
        text = section.strip()
        if not text:
            continue
        title = text.splitlines()[0].lstrip("# ").strip()[:80]
        if any(
            key.lower() in title.lower()
            for key in (
                "statement",
                "用途",
                "适用",
                "参数",
                "推荐",
                "常见",
                "failure",
                "proof",
            )
        ):
            chunks.append((title or "section", _item_search_text(item)[:1000] + "\n\n" + text))
    if not chunks:
        chunks.append(("full", _item_search_text(item)))
    return chunks


def _extract_sections(body: str, keywords: list[str]) -> str:
    chunks = re.split(r"(?=^#{2,3}\s+)", body, flags=re.M)
    selected = [
        c.strip()
        for c in chunks
        if any(k.lower() in c[:200].lower() for k in keywords)
    ]
    return "\n\n".join(selected[:4]) if selected else body[:2000]


def _clip(text: str, limit: int) -> str:
    return text if len(text) <= limit else text[:limit] + f"\n... (truncated, {len(text)} chars total)"

