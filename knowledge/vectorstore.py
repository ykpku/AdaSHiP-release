"""
ChromaDB-backed vector store for Coq theorem / proof examples.

Supports:
  - Indexing .v files from a project directory
  - Semantic search for similar proofs, tactics, lemmas
  - Incremental updates (skip already-indexed files)
"""
from __future__ import annotations

import hashlib
import re
from pathlib import Path
from textwrap import dedent

import chromadb
from chromadb.config import Settings

from config import settings


def _silence_chroma_onnx_warning(enabled: bool = True) -> None:
    """Mute chromadb's default-embedding ONNX provider chatter.

    We avoid passing a custom embedding function on purpose: doing so renames
    the collection's recorded EF from ``default`` to ``onnx_mini_lm_l6_v2`` and
    makes chromadb reject every pre-existing persisted collection with an
    "embedding function conflict". Raising the noisy logger's level removes the
    ``WARNING: No ONNX providers provided ...`` line while keeping the default
    embedding function and on-disk collections fully compatible.

    Gated by ``logging.mute_onnx_provider_warning``; a no-op when disabled, and
    never touches any other logger.
    """
    if not enabled:
        return
    import logging as _logging

    _logging.getLogger(
        "chromadb.utils.embedding_functions.onnx_mini_lm_l6_v2"
    ).setLevel(_logging.ERROR)


def _file_hash(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()[:16]


_PROOF_BLOCK_RE = re.compile(
    r"((?:Lemma|Theorem|Corollary|Proposition|Example|Fact)\s+\S+[\s\S]*?)"
    r"(Proof\.[\s\S]*?(?:Qed|Defined|Admitted|Abort)\.)",
    re.MULTILINE,
)

_TACTIC_LINE_RE = re.compile(r"^\s*[-+*]?\s*(\w+)", re.MULTILINE)


def _extract_chunks(content: str, file_path: str) -> list[dict]:
    """Split a .v file into meaningful chunks for embedding."""
    chunks: list[dict] = []

    for m in _PROOF_BLOCK_RE.finditer(content):
        stmt = m.group(1).strip()
        proof = m.group(2).strip()
        full_text = f"{stmt}\n{proof}"

        tactics = _TACTIC_LINE_RE.findall(proof)
        tactic_summary = ", ".join(dict.fromkeys(tactics))

        chunks.append({
            "text": full_text,
            "metadata": {
                "source": file_path,
                "type": "proof_block",
                "tactics": tactic_summary,
            },
        })

    if not chunks:
        for i in range(0, len(content), 1500):
            segment = content[i : i + 1500]
            chunks.append({
                "text": segment,
                "metadata": {
                    "source": file_path,
                    "type": "code_segment",
                },
            })
    return chunks


class ProofVectorStore:
    """Manages a ChromaDB collection of Coq proof embeddings."""

    def __init__(
        self,
        persist_dir: str | None = None,
        collection_name: str | None = None,
    ):
        cfg = settings.get_chroma_config()
        persist_dir = str(Path(persist_dir or cfg["persist_dir"]).expanduser())
        collection_name = collection_name or cfg["collection"]
        Path(persist_dir).mkdir(parents=True, exist_ok=True)

        self._client = chromadb.PersistentClient(
            path=persist_dir,
            settings=Settings(anonymized_telemetry=False),
        )
        _silence_chroma_onnx_warning(
            settings.get_logging_config()["mute_onnx_provider_warning"]
        )
        self._collection = self._client.get_or_create_collection(
            name=collection_name,
            metadata={"hnsw:space": "cosine"},
        )

    @property
    def count(self) -> int:
        return self._collection.count()

    def index_file(self, file_path: Path) -> int:
        """Index a single .v file. Returns number of chunks added."""
        content = file_path.read_text(errors="replace")
        rel_path = str(file_path)
        chunks = _extract_chunks(content, rel_path)
        if not chunks:
            return 0

        ids = [f"{_file_hash(file_path)}_{i}" for i in range(len(chunks))]
        texts = [c["text"] for c in chunks]
        metas = [c["metadata"] for c in chunks]

        self._collection.upsert(ids=ids, documents=texts, metadatas=metas)
        return len(chunks)

    def index_directory(self, root: Path, glob: str = "**/*.v") -> int:
        """Recursively index all .v files under *root*."""
        total = 0
        for f in sorted(root.glob(glob)):
            if f.is_file():
                total += self.index_file(f)
        return total

    def search(self, query: str, n_results: int = 5) -> list[dict]:
        """Semantic search for proofs / tactics similar to *query*."""
        results = self._collection.query(
            query_texts=[query],
            n_results=n_results,
            include=["documents", "metadatas", "distances"],
        )
        out: list[dict] = []
        for doc, meta, dist in zip(
            results["documents"][0],
            results["metadatas"][0],
            results["distances"][0],
        ):
            out.append({"text": doc, "metadata": meta, "distance": dist})
        return out

    def search_by_tactic(self, tactic: str, n_results: int = 5) -> list[dict]:
        """Search for proofs that use a specific tactic."""
        results = self._collection.query(
            query_texts=[f"proof using {tactic} tactic"],
            n_results=n_results,
            where={"type": "proof_block"},
            include=["documents", "metadatas", "distances"],
        )
        out: list[dict] = []
        if results["documents"]:
            for doc, meta, dist in zip(
                results["documents"][0],
                results["metadatas"][0],
                results["distances"][0],
            ):
                out.append({"text": doc, "metadata": meta, "distance": dist})
        return out
