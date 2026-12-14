"""Periodic memory maintenance: decay, deduplicate, and archive."""

from __future__ import annotations

import hashlib
import re
from collections import defaultdict

from memory.models import MemoryItem
from memory.store import MemoryStore


class MemoryMaintainer:
    """Small deterministic maintenance pass.

    This is intentionally conservative: it only merges near-identical cards by
    normalized body hash. More semantic pattern consolidation should remain a
    reviewed candidate workflow, not an automatic destructive rewrite.
    """

    def __init__(self, store: MemoryStore) -> None:
        self.store = store

    def run(self, *, decay_delta: float = 0.1) -> dict[str, int]:
        # Load the cards once and share the objects across all stages (each
        # stage used to re-scan and re-parse the whole card directory). All
        # writes defer the manifest rebuild to a single pass at batch exit.
        with self.store.batch():
            items = self.store.list_items(
                types=["proof_pattern", "failure_pattern"], include_pending=False
            )
            self._decay_unused(items, delta=decay_delta)
            merged = self._merge_duplicate_bodies(items)
            similar = self._merge_similar_cards(items)
            archived = self._archive_low_confidence(items)
        return {"merged": merged + similar, "archived": archived}

    def _decay_unused(self, items: list[MemoryItem], *, delta: float) -> None:
        changed: list[MemoryItem] = []
        for item in items:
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
            self.store.save_many(changed)

    def _merge_duplicate_bodies(self, items: list[MemoryItem]) -> int:
        groups: dict[tuple[str, str], list] = defaultdict(list)
        for item in items:
            if item.merged_into or item.status == "archived":
                continue
            groups[(item.type, _body_hash(item.body))].append(item)

        merged = 0
        changed: list[MemoryItem] = []
        for (_typ, _hash), items in groups.items():
            if len(items) <= 1:
                continue
            items.sort(
                key=lambda i: (-i.confidence, -i.success_count, i.path.name)
            )
            keeper = items[0]
            for dup in items[1:]:
                keeper.confidence = min(
                    10.0,
                    max(keeper.confidence, dup.confidence)
                    + min(0.2, dup.confidence / 100.0),
                )
                keeper.usage_count += dup.usage_count
                keeper.success_count += dup.success_count
                keeper.failure_count += dup.failure_count
                for attr in (
                    "tags",
                    "agents",
                    "related_patterns",
                    "related_failures",
                    "related_lemmas",
                    "source_vcs",
                ):
                    merged_list = list(getattr(keeper, attr))
                    for value in getattr(dup, attr):
                        if value not in merged_list:
                            merged_list.append(value)
                    setattr(keeper, attr, merged_list)
                dup.status = "archived"
                dup.merged_into = keeper.id
                changed.append(dup)
                merged += 1
            changed.append(keeper)
        if changed:
            self.store.save_many(changed)
        return merged

    def _merge_similar_cards(self, all_items: list[MemoryItem]) -> int:
        items = [i for i in all_items if i.status == "active" and not i.merged_into]
        # Term sets are computed once per card, not once per pair.
        terms_by_id = {
            item.id: _terms(item.body + " " + item.description) for item in items
        }
        merged = 0
        changed: dict[str, MemoryItem] = {}
        by_type: dict[str, list[MemoryItem]] = defaultdict(list)
        for item in items:
            if terms_by_id[item.id]:
                by_type[item.type].append(item)
        for bucket in by_type.values():
            # Jaccard >= threshold requires |smaller| / |larger| >= threshold,
            # so after sorting by term-set size only a narrow window of
            # candidates needs an actual set intersection.
            bucket.sort(key=lambda i: len(terms_by_id[i.id]))
            for i, left in enumerate(bucket):
                if left.status != "active" or left.merged_into:
                    continue
                left_terms = terms_by_id[left.id]
                for right in bucket[i + 1 :]:
                    right_terms = terms_by_id[right.id]
                    if len(left_terms) < _SIMILARITY_THRESHOLD * len(right_terms):
                        break  # sorted by size: no later candidate can match
                    if (
                        right.status != "active"
                        or right.merged_into
                    ):
                        continue
                    sim = _jaccard(left_terms, right_terms)
                    if sim < _SIMILARITY_THRESHOLD:
                        continue
                    self._merge_into(left, right, bonus=min(0.4, sim / 3.0))
                    changed[left.id] = left
                    changed[right.id] = right
                    merged += 1
        if changed:
            self.store.save_many(changed.values())
        return merged

    def _merge_into(self, keeper, dup, *, bonus: float) -> None:
        keeper.confidence = min(10.0, max(keeper.confidence, dup.confidence) + bonus)
        keeper.usage_count += dup.usage_count
        keeper.success_count += dup.success_count
        keeper.failure_count += dup.failure_count
        for attr in (
            "tags",
            "agents",
            "related_patterns",
            "related_failures",
            "related_lemmas",
            "source_vcs",
        ):
            merged_list = list(getattr(keeper, attr))
            for value in getattr(dup, attr):
                if value not in merged_list:
                    merged_list.append(value)
            setattr(keeper, attr, merged_list)
        dup.status = "merged"
        dup.merged_into = keeper.id

    def _archive_low_confidence(self, items: list[MemoryItem]) -> int:
        changed: list[MemoryItem] = []
        for item in items:
            if item.confidence < 2.0 and item.status not in {"archived", "merged"}:
                item.status = "archived"
                changed.append(item)
        if changed:
            self.store.save_many(changed)
        return len(changed)


_SIMILARITY_THRESHOLD = 0.92


def _body_hash(body: str) -> str:
    normalized = "\n".join(line.strip() for line in body.splitlines() if line.strip())
    return hashlib.sha256(normalized.encode("utf-8")).hexdigest()[:16]


def _terms(text: str) -> set[str]:
    raw = re.findall(r"[A-Za-z_][A-Za-z0-9_']+|[一-龥]{2,}", text.lower())
    stop = {"theorem", "lemma", "proof", "goal", "with", "from", "forall"}
    return {t for t in raw if len(t) >= 2 and t not in stop}


def _jaccard(left: set[str], right: set[str]) -> float:
    if not left or not right:
        return 0.0
    return len(left & right) / len(left | right)
