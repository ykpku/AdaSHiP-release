from __future__ import annotations

from memory.models import MemoryQuery
from memory.extraction import MemoryExtractor
from memory.manager import MemoryManager
from memory.maintenance import MemoryMaintainer
from memory.review import MemoryReview
from memory.retriever import MemoryRetriever
from memory.store import MemoryStore
from config import settings
from agents.prove_agent import ProveAgent
from storage.idea_store import ProofIdea, ProofStep


def test_memory_store_round_trips_markdown(tmp_path):
    store = MemoryStore(tmp_path / "mem", initial_confidence=5.0)
    path = store.create_candidate(
        typ="failure_pattern",
        slug="char_array_merge_failure",
        title="char array merge failure",
        description="sep_apply fails when resources are reversed",
        body="## 错误\nCannot find witness",
        metadata={
            "agents": ["prove"],
            "tags": ["char_array", "store_char_array_merge"],
            "error_signatures": ["Cannot find witness"],
        },
        confidence=4.0,
    )

    item = store.load_path(path)
    assert item is not None
    assert item.id == "failure://char_array_merge_failure"
    assert item.type == "failure_pattern"
    assert item.agents == ["prove"]
    assert item.tags == ["char_array", "store_char_array_merge"]
    assert item.confidence == 4.0


def test_confidence_updates_and_status_transitions(tmp_path):
    store = MemoryStore(tmp_path / "mem", initial_confidence=5.0)
    path = store.create_candidate(
        typ="proof_pattern",
        slug="p",
        title="p",
        description="pattern",
        body="body",
        confidence=5.0,
    )
    item = store.load_path(path)
    assert item is not None
    item.status = "active"
    store.save(item)

    store.record_usage([item.id], outcome="success")
    updated = store.load_path(path)
    assert updated is not None
    assert updated.confidence > 5.0
    assert updated.success_count == 1

    store.record_usage([item.id], outcome="failure", delta=4.0)
    lowered = store.load_path(path)
    assert lowered is not None
    assert lowered.confidence < 2.0
    assert lowered.status == "archived"


def test_retriever_ignores_vc_name_similarity_for_pattern_choice(tmp_path):
    store = MemoryStore(tmp_path / "mem", initial_confidence=5.0)
    store.create_memory(
        typ="proof_pattern",
        slug="char_array_missing_merge",
        title="char array missing merge",
        description="merge missing_i_rec with point-to into store_char_array",
        body="store_char_array_missing_i_rec replace_Znth store_char_array_merge",
        metadata={
            "tags": ["store_char_array_missing_i_rec", "replace_Znth"],
            "source_vcs": ["char_array_strategy19_correctness"],
        },
        confidence=7.0,
    )

    retriever = MemoryRetriever(store)
    results = retriever.search(
        MemoryQuery(
            agent="idea-plan",
            theorem="char_array_strategy19_correctness",
            goal_text="store_char_array_missing_i_rec p i 0 n l |-- store_char_array p n (replace_Znth i v l)",
        )
    )

    assert results
    assert results[0].item.id == "proof://char_array_missing_merge"


def test_step_memory_refs_are_persisted():
    step = ProofStep(
        index=1,
        description="merge char array",
        related_failures=["failure://char-array-merge-resource-order"],
        related_lemmas=["lemma://store_char_array_merge"],
    )

    assert step.memory_refs() == (
        "failure://char-array-merge-resource-order",
        "lemma://store_char_array_merge",
    )


def test_explicit_step_refs_expand_full_failure_memory(tmp_path):
    root = tmp_path / "mem"
    store = MemoryStore(root, initial_confidence=5.0)
    store.create_memory(
        typ="failure_pattern",
        slug="char_array_merge_resource_order",
        title="resource order",
        description="avoid sep_apply when order is reversed",
        body="## 推荐修复\n```coq\neapply derivable1_trans.\n```",
        metadata={"agents": ["prove"]},
        confidence=8.0,
    )
    manager = MemoryManager(
        {
            "enabled": True,
            "root": str(root),
            "prefetch_enabled": False,
            "extraction_enabled": False,
            "maintenance_enabled": False,
        }
    )

    text = manager.attachment_for_agent(
        "prove",
        query=MemoryQuery(
            agent="prove",
            goal_text="store_char_array_missing_i_rec |-- store_char_array",
            related_memory_ids=("failure://char_array_merge_resource_order",),
        ),
    )

    assert "failure://char_array_merge_resource_order" in text
    assert "eapply derivable1_trans" in text


def test_maintenance_merges_duplicate_active_memories(tmp_path):
    store = MemoryStore(tmp_path / "mem", initial_confidence=5.0)
    store.create_memory(
        typ="failure_pattern",
        slug="dup_a",
        title="dup a",
        description="a",
        body="same body",
        confidence=7.0,
    )
    store.create_memory(
        typ="failure_pattern",
        slug="dup_b",
        title="dup b",
        description="b",
        body="same body",
        confidence=6.0,
    )

    stats = MemoryMaintainer(store).run(decay_delta=0.0)

    assert stats["merged"] == 1
    archived = [i for i in store.list_items() if i.status == "archived"]
    assert len(archived) == 1
    assert archived[0].merged_into == "failure://dup_a"


def test_lemma_candidate_bypasses_review_queue(tmp_path):
    store = MemoryStore(tmp_path / "mem", initial_confidence=5.0)
    store.create_candidate(
        typ="lemma_knowledge",
        slug="store_char_array_merge",
        title="store_char_array_merge",
        description="candidate",
        body="## Lemma statement\n```coq\nLemma store_char_array_merge : True.\n```\n\n## 用途\nUse after Check store_char_array_merge.",
        confidence=4.0,
    )
    review = MemoryReview(store)
    # Lemma knowledge goes live immediately and never enters the review queue.
    assert review.pending() == []
    item = store.get("lemma://store_char_array_merge")
    assert item is not None
    assert item.status == "active"
    assert item.review_status == "auto_approved"
    assert item.is_active_for_retrieval
    assert item.confidence == 4.0


def test_pattern_candidate_goes_live_immediately(tmp_path):
    store = MemoryStore(tmp_path / "mem", initial_confidence=5.0)
    store.create_candidate(
        typ="failure_pattern",
        slug="bad_entailer_loop",
        title="bad_entailer_loop",
        description="candidate",
        body="## 失败模式\nentailer! 在缺少 witness 时循环。\n\n## 规避\n先 Exists 再 entailer!.",
        confidence=4.0,
    )
    review = MemoryReview(store)
    # Pattern candidates also bypass the review quarantine now.
    assert review.pending() == []
    item = store.get("failure://bad_entailer_loop")
    assert item is not None
    assert item.status == "active"
    assert item.review_status == "auto_approved"
    assert item.is_active_for_retrieval
    assert item.confidence == 4.0
    # Card is written into the active dir, not the pending candidates dir.
    assert "failure_patterns" in str(item.path)
    assert "pending" not in str(item.path)


def test_lemma_knowledge_uses_sqlite_fts_not_markdown(tmp_path):
    store = MemoryStore(tmp_path / "mem", initial_confidence=5.0)
    store.create_candidate(
        typ="lemma_knowledge",
        slug="store_char_array_merge",
        title="store_char_array_merge",
        description="merge adjacent char array predicates",
        body=(
            "## Lemma statement\n```coq\n"
            "Lemma store_char_array_merge : True.\n"
            "```\n\n## 用途\nUse after Check store_char_array_merge."
        ),
        metadata={"tags": ["store_char_array", "merge"]},
        confidence=4.0,
    )

    assert (tmp_path / "mem" / "lemma_knowledge.sqlite3").exists()
    assert not list((tmp_path / "mem").rglob("lemma_knowledge_candidates/*.md"))

    hits = store.lemma_db.search("store_char_array merge", include_pending=True)
    assert [item.id for item in hits] == ["lemma://store_char_array_merge"]


def test_retriever_uses_lemma_fts_without_scanning_markdown(tmp_path):
    store = MemoryStore(tmp_path / "mem", initial_confidence=5.0)
    store.create_memory(
        typ="lemma_knowledge",
        slug="store_char_array_merge",
        title="store_char_array_merge",
        description="merge adjacent char array predicates",
        body=(
            "## Lemma statement\n```coq\n"
            "Lemma store_char_array_merge : True.\n"
            "```\n\n## 用途\nUse after Check store_char_array_merge."
        ),
        metadata={"tags": ["store_char_array", "merge"]},
        confidence=8.0,
    )

    retriever = MemoryRetriever(store)
    results = retriever.search(
        MemoryQuery(
            agent="prove",
            goal_text="need to merge store_char_array predicates",
        )
    )

    assert any(res.item.id == "lemma://store_char_array_merge" for res in results)


def test_default_memory_root_is_global_not_verify_project(tmp_path):
    config_path = tmp_path / "config.yaml"
    config_path.write_text(
        "paths:\n  verify_root: /path/to/SomeProject\nmemory:\n  root: ''\n",
        encoding="utf-8",
    )

    cfg = settings.get_memory_config(config_path)

    assert cfg["root"].endswith(".prover-agent/memory")
    assert "SomeProject" not in cfg["root"]


def test_query_result_extraction_creates_active_lemma(tmp_path):
    root = tmp_path / "mem"
    manager = MemoryManager(
        {
            "enabled": True,
            "root": str(root),
            "prefetch_enabled": False,
            "extraction_enabled": True,
            "auto_candidates": True,
            "maintenance_enabled": False,
        }
    )
    manual = tmp_path / "foo.v"
    manual.write_text(
        "Lemma store_char_array_merge : True.\nProof.\nexact I.\nQed.\n",
        encoding="utf-8",
    )

    paths = manager.extract_from_query_result(
        theorem="proof_of_x",
        func="x",
        query="Search store_char_array.",
        query_output="- `store_char_array_merge`\n  Lemma store_char_array_merge : True.",
        manual_path=manual,
    )

    assert paths
    # Lemma knowledge goes live immediately (no review quarantine), so it must
    # be visible to default retrieval without include_pending.
    item = manager.store.get("lemma://query_lemma_store_char_array_merge")
    assert item is not None
    assert item.status == "active"
    assert item.is_active_for_retrieval
    assert "Proof." in item.body


def test_memory_extraction_skips_fallback_and_markup_polluted_patterns(tmp_path):
    store = MemoryStore(tmp_path / "mem", initial_confidence=5.0)
    idea = ProofIdea(
        theorem="proof_of_bad",
        func="tick/foo",
        goal="|-Bad_wit_1",
        summary="",
        final_proof="unfold Bad_wit_1; intros; lia.",
    )
    step = idea.add_step(
        description="探索式推进：先 intros，再检查目标形态决定下一步。",
        expected_tactic="intros.",
        expected_state_change="将全部全称量词/蕴含前件引入上下文。",
        rationale="缺乏结构化计划时的安全首步。",
    )
    step.actual_tactic = "unfold Bad_wit_1; intros.</think>"
    step.attempts.append(
        {
            "kind": "tactic",
            "status": "checked",
            "tactic": "intros.</think>",
            "error": "Coq: Syntax Error: Lexer: Undefined token",
        }
    )

    written = MemoryExtractor(store).extract_after_theorem(
        idea=idea,
        outcome_status="completed",
        statement="Lemma proof_of_bad : Bad_wit_1.",
        manual_path=tmp_path / "bad.v",
    )

    assert written == []
    assert store.list_items(include_pending=True) == []


def test_prove_parser_keeps_pose_proof_tactic():
    suggestion = ProveAgent._parse(
        "# 思路: add useful hypothesis\n"
        "```coq\n"
        "pose proof (prove_i_lt_n l n i H H7 H9 H1) as H_i_lt_n.\n"
        "```"
    )

    assert not suggestion.is_done
    assert not suggestion.is_empty
    assert "pose proof" in suggestion.tactic

