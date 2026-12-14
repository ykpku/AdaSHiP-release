"""High-level memory facade used by the orchestrator."""

from __future__ import annotations

import logging
from pathlib import Path

from memory.extraction import MemoryExtractor
from memory.maintenance import MemoryMaintainer
from memory.models import MemoryQuery, MemorySearchResult
from memory.prefetch import MemoryPrefetcher
from memory.retriever import MemoryRetriever, referenced_memory_ids
from memory.store import MemoryStore
from storage.idea_store import ProofIdea

log = logging.getLogger(__name__)


class MemoryManager:
    """Coordinates storage, retrieval, prefetch, and extraction."""

    def __init__(self, cfg: dict) -> None:
        self.enabled = bool(cfg.get("enabled", True))
        self.store = MemoryStore(
            cfg.get("root", ""),
            initial_confidence=float(cfg.get("initial_confidence", 5.0)),
        )
        self.retriever = MemoryRetriever(
            self.store,
            chroma_persist_dir=str(cfg.get("chroma_persist_dir", "")),
            chroma_collection=str(cfg.get("chroma_collection", "coq_proofs")),
            max_attachment_chars=int(cfg.get("max_attachment_chars", 16000)),
            mute_onnx_provider_warning=bool(
                cfg.get("mute_onnx_provider_warning", True)
            ),
        )
        self.prefetcher = MemoryPrefetcher(
            self.retriever,
            enabled=self.enabled and bool(cfg.get("prefetch_enabled", True)),
        )
        self.extractor = MemoryExtractor(
            self.store,
            enabled=self.enabled and bool(cfg.get("extraction_enabled", True)),
            auto_candidates=bool(cfg.get("auto_candidates", True)),
            source_roots=cfg.get("source_roots") or [],
        )
        self.maintainer = MemoryMaintainer(self.store)
        self.maintenance_enabled = bool(cfg.get("maintenance_enabled", True))
        if self.enabled:
            if self.maintenance_enabled:
                self.maintainer.run(decay_delta=float(cfg.get("decay_delta", 0.1)))
            self.retriever.index_lemma_knowledge()

    def start_prefetch(self, query: MemoryQuery) -> None:
        if not self.enabled:
            return
        self.prefetcher.start(query)

    def current_results(self) -> list[MemorySearchResult]:
        if not self.enabled:
            return []
        return self.prefetcher.peek()

    def attachment_for_agent(
        self,
        agent: str,
        *,
        query: MemoryQuery | None = None,
        full_ids: tuple[str, ...] = (),
    ) -> str:
        if not self.enabled:
            return ""
        results = self.current_results()
        explicit_ids = list(full_ids)
        if query is not None:
            for ref in query.related_memory_ids:
                if ref not in explicit_ids:
                    explicit_ids.append(ref)
        # Expand references from already-selected proof/lemma memories. This
        # completes the progressive chain: proof step/pattern summary first,
        # full failure/lemma memory only when referenced.
        for res in results:
            for ref in referenced_memory_ids(res.item):
                if ref.startswith(("failure://", "lemma://")) and ref not in explicit_ids:
                    explicit_ids.append(ref)
        # Do not synchronously retrieve here. Prefetch is intentionally
        # non-blocking; if the latest result is not ready, the agent simply
        # uses the previous ready candidates or no memory for this turn.
        _ = query
        if not results and not explicit_ids:
            return ""
        selected_ids = [r.item.id for r in results] + explicit_ids
        self.store.record_usage(selected_ids, outcome="used", delta=0.0)
        return self.retriever.render_attachment(
            results, agent=agent, full_ids=tuple(explicit_ids)
        )

    def record_success(self, ids: list[str] | tuple[str, ...]) -> None:
        if self.enabled and ids:
            self.store.record_usage(ids, outcome="success")

    def record_failure(self, ids: list[str] | tuple[str, ...]) -> None:
        if self.enabled and ids:
            self.store.record_usage(ids, outcome="failure")

    def extract_after_theorem(
        self,
        *,
        idea: ProofIdea,
        outcome_status: str,
        statement: str,
        manual_path: Path,
    ) -> list[Path]:
        if not self.enabled:
            return []
        # One theorem can emit several candidate cards; defer the manifest
        # rebuild to a single pass instead of one rebuild per card.
        with self.store.batch():
            paths = self.extractor.extract_after_theorem(
                idea=idea,
                outcome_status=outcome_status,
                statement=statement,
                manual_path=manual_path,
            )
        if paths:
            self.retriever.index_lemma_knowledge()
            if self.maintenance_enabled:
                self.maintainer.run(decay_delta=0.0)
        return paths

    def extract_from_query_result(
        self,
        *,
        theorem: str,
        func: str,
        query: str,
        query_output: str,
        manual_path: Path,
    ) -> list[Path]:
        if not self.enabled:
            return []
        with self.store.batch():
            paths = self.extractor.extract_from_query_result(
                theorem=theorem,
                func=func,
                query=query,
                query_output=query_output,
                manual_path=manual_path,
            )
        if paths:
            self.retriever.index_lemma_knowledge()
        return paths

    def maintain(self) -> dict[str, int]:
        """Explicit maintenance: dedup/decay plus a full Chroma rebuild."""
        if not self.enabled:
            return {"merged": 0, "archived": 0}
        stats = self.maintainer.run()
        self.retriever.index_lemma_knowledge(full=True)
        return stats

    def shutdown(self) -> None:
        self.prefetcher.shutdown()

