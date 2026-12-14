"""Review helpers for pending memory candidates."""

from __future__ import annotations

from dataclasses import dataclass

from memory.store import MemoryStore


@dataclass
class ReviewEntry:
    id: str
    type: str
    path: str
    confidence: float
    warnings: list[str]


class MemoryReview:
    def __init__(self, store: MemoryStore) -> None:
        self.store = store

    def pending(self) -> list[ReviewEntry]:
        out: list[ReviewEntry] = []
        for item in self.store.list_items(include_pending=True):
            if item.status != "pending":
                continue
            out.append(
                ReviewEntry(
                    id=item.id,
                    type=item.type,
                    path=str(item.path),
                    confidence=item.confidence,
                    warnings=self.store.validate_item(item),
                )
            )
        return out

    def promote(self, mem_id: str, *, confidence: float | None = None) -> str:
        path = self.store.promote_candidate(mem_id, confidence=confidence)
        if path is None:
            raise ValueError(f"pending memory not found: {mem_id}")
        return str(path)

    def reject(self, mem_id: str, *, reason: str = "") -> str:
        path = self.store.reject_candidate(mem_id, reason=reason)
        if path is None:
            raise ValueError(f"pending memory not found: {mem_id}")
        return str(path)

