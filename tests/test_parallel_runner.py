"""Unit tests for parallel proving helpers and the new config knobs.

These deliberately avoid spawning real worker processes (which would need
rocq-mcp + an LLM); they cover the pure, fast logic: file partitioning,
per-worker memory isolation, seeding, and config plumbing.
"""

from __future__ import annotations

from pathlib import Path

from config import settings
from pipeline.parallel_runner import (
    _seed_worker_memory,
    _worker_memory_dirs,
    count_admitted_theorems,
    merge_worker_memory_back,
    partition_files,
    partition_files_by_theorems,
)


def test_partition_round_robin_balances():
    files = [Path(f"f{i}.v") for i in range(7)]
    buckets = partition_files(files, 3)
    assert buckets == [["f0.v", "f3.v", "f6.v"], ["f1.v", "f4.v"], ["f2.v", "f5.v"]]
    # No file lost or duplicated.
    flat = [f for b in buckets for f in b]
    assert sorted(flat) == sorted(str(f) for f in files)


def test_partition_drops_empty_buckets_when_few_files():
    buckets = partition_files([Path("a.v")], 4)
    assert buckets == [["a.v"]]


def test_partition_lpt_minimises_makespan():
    # Round-robin would interleave by position and badly unbalance these; LPT
    # should isolate the heavy file and balance the rest.
    files = ["big.v", "a.v", "b.v", "c.v", "d.v"]
    weights = [10, 3, 3, 2, 2]
    buckets = partition_files(files, 2, weights=weights)

    # Every file placed exactly once, no file split.
    flat = sorted(f for b in buckets for f in b)
    assert flat == sorted(files)

    w = dict(zip(files, weights))
    loads = sorted(sum(w[f] for f in b) for b in buckets)
    # LPT: big.v(10) on one bucket, the rest (3+3+2+2=10) on the other → 10/10.
    assert loads == [10, 10]
    # The heavy file is alone on its bucket.
    assert any(b == ["big.v"] for b in buckets)


def test_partition_lpt_is_deterministic_on_ties():
    files = ["a.v", "b.v", "c.v", "d.v"]
    weights = [1, 1, 1, 1]
    b1 = partition_files(files, 2, weights=weights)
    b2 = partition_files(files, 2, weights=weights)
    assert b1 == b2
    # Equal weights split evenly.
    assert sorted(len(b) for b in b1) == [2, 2]


def test_count_admitted_theorems(tmp_path):
    # ``Admitted.`` is line-anchored (same convention the orchestrator uses to
    # find pending theorems), so each pending lemma ends with it on its own line.
    f = tmp_path / "x_proof_manual.v"
    f.write_text(
        "Lemma a : True.\n"
        "Proof.\n"
        "Admitted.\n"
        "Lemma b : True.\n"
        "  Admitted.\n"
        "Lemma c : True. Proof. exact I. Qed.\n",
        encoding="utf-8",
    )
    assert count_admitted_theorems(f) == 2
    assert count_admitted_theorems(tmp_path / "missing.v") == 0


def test_partition_by_theorems_weighs_by_admitted(tmp_path):
    heavy = tmp_path / "heavy.v"
    heavy.write_text("Admitted.\n" * 5, encoding="utf-8")
    light = tmp_path / "light.v"
    light.write_text("Admitted.\n", encoding="utf-8")
    buckets, weights = partition_files_by_theorems([heavy, light], 2)
    assert weights[str(heavy)] == 5
    assert weights[str(light)] == 1
    # Two files, two buckets → one each.
    assert sorted(len(b) for b in buckets) == [1, 1]


def test_worker_dirs_are_siblings_not_nested():
    mem, ch = _worker_memory_dirs("/base/memory_storage", "/base/chroma_db", 1)
    # Worker dir must NOT be inside the base (otherwise seeding copies itself).
    assert "/memory_storage_parallel/worker_1" in mem
    assert "memory_storage/" not in mem.replace("memory_storage_parallel", "X")
    assert "/chroma_db_parallel/worker_1" in ch


def test_seed_worker_memory_copies_cards_skips_chroma(tmp_path):
    base = tmp_path / "memory_storage"
    (base / "proof_patterns").mkdir(parents=True)
    (base / "proof_patterns" / "p.md").write_text("card", encoding="utf-8")
    (base / "chroma_db").mkdir()
    (base / "chroma_db" / "big.bin").write_text("x", encoding="utf-8")

    worker = tmp_path / "memory_storage_parallel" / "worker_0"
    _seed_worker_memory(str(base), str(worker), seed=True)

    assert (worker / "proof_patterns" / "p.md").read_text() == "card"
    # Chroma must NOT be copied (each worker rebuilds its own index).
    assert not (worker / "chroma_db").exists()


def test_seed_disabled_creates_empty_dir(tmp_path):
    base = tmp_path / "memory_storage"
    (base / "proof_patterns").mkdir(parents=True)
    (base / "proof_patterns" / "p.md").write_text("card", encoding="utf-8")
    worker = tmp_path / "out" / "worker_1"
    _seed_worker_memory(str(base), str(worker), seed=False)
    assert worker.exists()
    assert not (worker / "proof_patterns").exists()


def test_eval_theorem_timeout_default_and_env_override(tmp_path, monkeypatch):
    cfg = tmp_path / "config.yaml"
    cfg.write_text("", encoding="utf-8")
    monkeypatch.delenv("PROVER_EVAL_THEOREM_TIMEOUT", raising=False)
    assert settings.get_eval_config(cfg)["theorem_timeout"] == 0.0
    monkeypatch.setenv("PROVER_EVAL_THEOREM_TIMEOUT", "90")
    assert settings.get_eval_config(cfg)["theorem_timeout"] == 90.0


def test_parallel_config_default_and_env_override(tmp_path, monkeypatch):
    cfg = tmp_path / "config.yaml"
    cfg.write_text("", encoding="utf-8")
    monkeypatch.delenv("PROVER_PARALLEL_WORKERS", raising=False)
    pc = settings.get_parallel_config(cfg)
    assert pc["workers"] == 1
    # New phased/merge knobs default on.
    assert pc["two_phase"] is True
    assert pc["merge_memory_back"] is True
    monkeypatch.setenv("PROVER_PARALLEL_WORKERS", "5")
    assert settings.get_parallel_config(cfg)["workers"] == 5


def test_example_config_has_no_secrets():
    cfg = Path(__file__).resolve().parents[1] / "config.example.yaml"
    text = cfg.read_text(encoding="utf-8")
    assert "sk-" not in text
    assert settings.get_eval_config(cfg)["max_steps_per_theorem"] == 800


def _make_card(root: Path, sub: str, name: str, text: str) -> None:
    d = root / sub
    d.mkdir(parents=True, exist_ok=True)
    (d / name).write_text(text, encoding="utf-8")


def test_merge_back_adds_new_cards_and_skips_identical(tmp_path):
    base = tmp_path / "memory_storage"
    # A pre-existing (seeded) card present in both base and worker, identical.
    _make_card(base, "proof_patterns", "shared.md", "same")
    w0 = tmp_path / "memory_storage_parallel" / "worker_0"
    w1 = tmp_path / "memory_storage_parallel" / "worker_1"
    _make_card(w0, "proof_patterns", "shared.md", "same")          # identical -> skip
    _make_card(w0, "pending/proof_pattern_candidates", "newA.md", "A")  # new -> copy
    _make_card(w1, "failure_patterns", "newB.md", "B")             # new -> copy

    copied = merge_worker_memory_back(str(base), [str(w0), str(w1)])

    assert copied == 2
    assert (base / "pending/proof_pattern_candidates" / "newA.md").read_text() == "A"
    assert (base / "failure_patterns" / "newB.md").read_text() == "B"
    # The identical shared card was not duplicated.
    assert not (base / "proof_patterns" / "shared__w0.md").exists()


def _card_text(
    mem_id: str,
    body: str,
    *,
    status: str = "active",
    updated_at: str = "2026-01-02T00:00:00Z",
    usage: int = 0,
) -> str:
    return (
        "---\n"
        f"id: {mem_id}\n"
        "type: proof_pattern\n"
        f"name: {mem_id.split('://')[-1]}\n"
        "description: d\n"
        "confidence: 5.0\n"
        f"status: {status}\n"
        f"usage_count: {usage}\n"
        "created_at: '2026-01-01T00:00:00Z'\n"
        f"updated_at: '{updated_at}'\n"
        "---\n\n"
        f"{body}\n"
    )


def test_merge_back_upserts_same_id_without_worker_suffix(tmp_path):
    base = tmp_path / "memory_storage"
    _make_card(
        base,
        "proof_patterns",
        "c.md",
        _card_text("proof://c", "old-body", updated_at="2026-01-01T00:00:00Z"),
    )
    w0 = tmp_path / "memory_storage_parallel" / "worker_0"
    # Same memory id, updated by the worker: must be merged into the base
    # card, never duplicated as c__w0.md.
    _make_card(
        w0,
        "proof_patterns",
        "c.md",
        _card_text("proof://c", "new-body", updated_at="2026-01-03T00:00:00Z", usage=3),
    )

    copied = merge_worker_memory_back(str(base), [str(w0)])

    assert copied == 1
    merged = (base / "proof_patterns" / "c.md").read_text()
    assert "new-body" in merged
    assert "usage_count: 3" in merged
    assert not (base / "proof_patterns" / "c__w0.md").exists()


def test_merge_back_skips_dead_cards_and_dedups_same_body_across_workers(tmp_path):
    base = tmp_path / "memory_storage"
    base.mkdir(parents=True)
    w0 = tmp_path / "memory_storage_parallel" / "worker_0"
    w1 = tmp_path / "memory_storage_parallel" / "worker_1"
    _make_card(
        w0, "proof_patterns", "dead.md", _card_text("proof://dead", "x", status="archived")
    )
    _make_card(w0, "proof_patterns", "dup.md", _card_text("proof://dup", "same-body"))
    # Second worker learned the same card under an auto-suffixed id.
    _make_card(w1, "proof_patterns", "dup_2.md", _card_text("proof://dup_2", "same-body"))

    copied = merge_worker_memory_back(str(base), [str(w0), str(w1)])

    assert copied == 1
    assert (base / "proof_patterns" / "dup.md").exists()
    assert not (base / "proof_patterns" / "dead.md").exists()
    assert not (base / "proof_patterns" / "dup_2.md").exists()


def test_merge_back_merges_new_lemma_entries_dedup_by_title(tmp_path):
    from memory.lemma_db import LemmaKnowledgeDB

    base = tmp_path / "memory_storage"
    base_db = LemmaKnowledgeDB(base)
    base_db.create_candidate(
        slug="seeded", title="seeded_lemma", description="", body="Lemma seeded_lemma : True."
    )

    w0 = tmp_path / "memory_storage_parallel" / "worker_0"
    w1 = tmp_path / "memory_storage_parallel" / "worker_1"
    db0 = LemmaKnowledgeDB(w0)
    db1 = LemmaKnowledgeDB(w1)
    # Seeded copy (same id+title as base) -> skipped.
    db0.create_candidate(
        slug="seeded", title="seeded_lemma", description="", body="Lemma seeded_lemma : True."
    )
    # Genuinely new entry -> merged.
    db0.create_candidate(
        slug="new_a", title="new_lemma_a", description="", body="Lemma new_lemma_a : True."
    )
    # Two workers learned the same lemma under different ids -> merged once.
    db0.create_candidate(
        slug="dup", title="dup_lemma", description="", body="Lemma dup_lemma : True."
    )
    db1.create_candidate(
        slug="dup_other_slug", title="dup_lemma", description="", body="Lemma dup_lemma : True."
    )

    copied = merge_worker_memory_back(str(base), [str(w0), str(w1)])

    assert copied == 2
    titles = sorted(it.title for it in base_db.list_items())
    assert titles == ["dup_lemma", "new_lemma_a", "seeded_lemma"]
    # Merged entries must be retrievable through FTS without include_pending.
    assert base_db.search("new_lemma_a")
