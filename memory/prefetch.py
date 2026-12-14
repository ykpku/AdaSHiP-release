"""Non-blocking memory prefetch support."""

from __future__ import annotations

import logging
from concurrent.futures import Future, ThreadPoolExecutor
from dataclasses import dataclass, field

from memory.models import MemoryQuery, MemorySearchResult
from memory.retriever import MemoryRetriever

log = logging.getLogger(__name__)


@dataclass
class PrefetchHandle:
    query: MemoryQuery
    future: Future | None = None
    fallback: list[MemorySearchResult] = field(default_factory=list)

    def ready(self) -> bool:
        return self.future is None or self.future.done()

    def result_or_fallback(self) -> list[MemorySearchResult]:
        if self.future is None:
            return self.fallback
        if not self.future.done():
            return self.fallback
        try:
            return self.future.result()
        except Exception:
            log.debug("memory prefetch failed", exc_info=True)
            return self.fallback


class MemoryPrefetcher:
    """Small wrapper around a background executor."""

    def __init__(self, retriever: MemoryRetriever, *, enabled: bool = True) -> None:
        self.retriever = retriever
        self.enabled = enabled
        self._executor = ThreadPoolExecutor(max_workers=1, thread_name_prefix="memory-prefetch")
        self._latest: PrefetchHandle | None = None

    def start(self, query: MemoryQuery) -> PrefetchHandle:
        if not self.enabled:
            handle = PrefetchHandle(query=query, fallback=[])
        else:
            future = self._executor.submit(self.retriever.search, query)
            handle = PrefetchHandle(query=query, future=future, fallback=self.peek())
        self._latest = handle
        return handle

    def peek(self) -> list[MemorySearchResult]:
        if self._latest is None:
            return []
        return self._latest.result_or_fallback()

    def shutdown(self) -> None:
        self._executor.shutdown(wait=False, cancel_futures=True)

