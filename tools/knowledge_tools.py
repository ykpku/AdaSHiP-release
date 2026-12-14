"""
Optional RAG tools backed by :class:`knowledge.vectorstore.ProofVectorStore`.

Not used by the default Phase-3 proof loop — kept so existing scripts and
the CLI ``/index`` flow continue to work.
"""
from __future__ import annotations

from pathlib import Path
from typing import Any

_store = None


def _get_store():
    global _store
    if _store is None:
        from knowledge.vectorstore import ProofVectorStore
        _store = ProofVectorStore()
    return _store


def search_similar_proofs(args: dict) -> str:
    query = args.get("query", "")
    n = int(args.get("n_results", 5))
    if not query:
        return "Error: search_similar_proofs requires 'query'"
    store = _get_store()
    if store.count == 0:
        return ("Knowledge base is empty. "
                "Use index_proof_directory to populate it first.")
    results = store.search(query, n_results=n)
    if not results:
        return "No similar proofs found."
    parts: list[str] = []
    for i, r in enumerate(results, 1):
        src = r["metadata"].get("source", "unknown")
        dist = r["distance"]
        parts.append(f"--- Result {i} (distance={dist:.3f}, source={src}) ---")
        parts.append(r["text"][:2000])
    return "\n".join(parts)


def search_by_tactic(args: dict) -> str:
    tactic = args.get("tactic_name") or args.get("tactic") or ""
    n = int(args.get("n_results", 5))
    if not tactic:
        return "Error: search_by_tactic requires 'tactic_name'"
    store = _get_store()
    if store.count == 0:
        return "Knowledge base is empty."
    results = store.search_by_tactic(tactic, n_results=n)
    if not results:
        return f"No proofs found using tactic '{tactic}'."
    parts: list[str] = []
    for i, r in enumerate(results, 1):
        src = r["metadata"].get("source", "unknown")
        parts.append(f"--- Result {i} (source={src}) ---")
        parts.append(r["text"][:2000])
    return "\n".join(parts)


def index_proof_directory(args: dict) -> str:
    directory = args.get("directory", "")
    glob_pattern = args.get("glob_pattern", "**/*.v")
    if not directory:
        return "Error: index_proof_directory requires 'directory'"
    p = Path(directory).expanduser()
    if not p.exists():
        return f"Error: directory not found – {directory}"
    store = _get_store()
    count = store.index_directory(p, glob=glob_pattern)
    return (f"Indexed {count} chunks from .v files in {directory}. "
            f"Total documents: {store.count}")


def knowledge_base_stats(_args: dict | None = None) -> str:
    store = _get_store()
    return f"Knowledge base contains {store.count} document chunks."


TOOL_SCHEMAS: dict[str, dict[str, Any]] = {
    "search_similar_proofs": {
        "description": "Semantic search over existing proofs (requires indexed ChromaDB).",
        "input_schema": {
            "type": "object",
            "properties": {"query": {"type": "string"}, "n_results": {"type": "integer"}},
            "required": ["query"],
        },
    },
    "search_by_tactic": {
        "description": "Find proofs that use a specific Coq tactic.",
        "input_schema": {
            "type": "object",
            "properties": {"tactic_name": {"type": "string"}, "n_results": {"type": "integer"}},
            "required": ["tactic_name"],
        },
    },
}
