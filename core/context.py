"""
Lightweight context compression for long proof sessions.

Keeps recent and high-value messages; summarises or drops the rest so the
conversation buffer stays under a soft token budget.
"""
from __future__ import annotations

import re
from typing import List


def estimate_tokens(text: str) -> int:
    return len(text) // 4


_PROOF_KEYWORDS = {
    "Proof.", "Qed.", "Admitted.", "Lemma", "Theorem", "witness",
    "rocq", "tactic", "entailer", "pre_process", "sep_apply",
    "safeExec", "store_", "Exists", "Intros",
}


def compress(
    messages: List[dict],
    max_tokens: int = 16000,
    *,
    keep_first: int = 1,
    keep_last: int = 8,
) -> List[dict]:
    """Trim ``messages`` so the total stays under ``max_tokens``.

    Strategy:
      1. Always keep the first ``keep_first`` (system prompt).
      2. Always keep the last ``keep_last`` messages.
      3. Middle messages: keep ones with code blocks / proof keywords; drop
         the rest, replacing them with one summary placeholder.
    """
    total = sum(estimate_tokens(m.get("content", "")) for m in messages)
    if total <= max_tokens:
        return messages

    head = messages[:keep_first]
    tail = messages[-keep_last:] if len(messages) > keep_last else messages[keep_first:]
    middle = messages[keep_first: len(messages) - keep_last]
    if not middle:
        return messages

    kept: List[dict] = []
    dropped = 0
    for m in middle:
        content = m.get("content", "")
        has_code = "```" in content
        has_keyword = any(kw in content for kw in _PROOF_KEYWORDS)
        if has_code or has_keyword:
            if len(content) > 2000:
                m = {**m, "content": _truncate(content, 2000)}
            kept.append(m)
        else:
            dropped += 1

    placeholder: List[dict] = []
    if dropped:
        placeholder = [{"role": "system",
                        "content": f"[{dropped} earlier messages omitted for brevity]"}]

    return head + placeholder + kept + tail


def _truncate(text: str, max_chars: int) -> str:
    blocks = list(re.finditer(r"```[\w]*\n[\s\S]*?```", text))
    if blocks:
        last = blocks[-1]
        if last.end() <= max_chars:
            return text[:max_chars]
        return text[: last.start()] + text[last.start(): last.start() + max_chars // 2] + "\n..."
    return text[:max_chars] + "..."
