"""AdaSHiP top-level facade (``ProverAgent``) — step-by-step theorem proving via rocq-mcp.

This module is now a thin facade that wires the *idea-agent* + *prove-agent*
pair to an external ``rocq-mcp`` MCP server and persists natural-language
proof strategies via :mod:`storage.idea_store`.

Public API::

    agent = build_agent()
    result = agent.prove_file(Path(".../foo_proof_manual.v"))

The heavy lifting lives in :mod:`agents.orchestrator`; this file is kept
deliberately short so that alternate entry-points (``run.py`` for batch,
``cli.py`` for interactive) can all share the exact same construction
logic.
"""

from __future__ import annotations

import logging
from dataclasses import dataclass
from pathlib import Path
from typing import Callable

from agents.idea_agent import IdeaAgent
from agents.decomposer import Decomposer
from agents.orchestrator import Orchestrator, ProofResult, TheoremOutcome
from agents.prove_agent import ProveAgent
from config import settings
from core.skill_prompt import BudgetSettings
from core.skill_registry import SkillRegistry
from memory.manager import MemoryManager
from pipeline.compiler import VerificationProject, VerifyPipeline
from storage.idea_store import IdeaStore
from tools.llm_client import LLMConfig

log = logging.getLogger(__name__)

__all__ = ["ProverAgent", "build_agent", "ProofResult", "TheoremOutcome"]


# ---------------------------------------------------------------------------
# ProverAgent
# ---------------------------------------------------------------------------


class ProverAgent:
    """Facade: owns idea/prove agents, pipeline, idea store, rocq-mcp config."""

    def __init__(
        self,
        *,
        idea_agent: IdeaAgent,
        prove_agent: ProveAgent,
        pipeline: VerifyPipeline,
        idea_store: IdeaStore,
        rocq_config: dict,
        eval_config: dict,
        memory_manager: MemoryManager | None = None,
        on_event: Callable[[str, dict], None] | None = None,
        decomposer: Decomposer | None = None,
        chip_config: dict | None = None,
    ) -> None:
        self.orchestrator = Orchestrator(
            idea_agent=idea_agent,
            prove_agent=prove_agent,
            pipeline=pipeline,
            idea_store=idea_store,
            rocq_config=rocq_config,
            eval_config=eval_config,
            memory_manager=memory_manager,
            on_event=on_event,
            decomposer=decomposer,
            chip_config=chip_config,
        )

    # ------------------------------------------------------------------
    # Public API
    # ------------------------------------------------------------------

    @property
    def project(self) -> VerificationProject:
        return self.orchestrator.project

    @property
    def pipeline(self) -> VerifyPipeline:
        return self.orchestrator.pipeline

    def prove_file(
        self,
        manual_path: Path,
        *,
        skip_prebuild: bool = False,
        only_theorems: list[str] | None = None,
    ) -> ProofResult:
        return self.orchestrator.prove_file(
            manual_path,
            skip_prebuild=skip_prebuild,
            only_theorems=only_theorems,
        )

    def prove_all(
        self,
        *,
        skip_prebuild: bool = False,
        on_file: Callable[[ProofResult], None] | None = None,
    ) -> list[ProofResult]:
        results: list[ProofResult] = []
        files = self.project.pending_proof_files()
        for f in files:
            r = self.prove_file(f, skip_prebuild=skip_prebuild)
            results.append(r)
            if on_file:
                try:
                    on_file(r)
                except Exception:
                    log.debug("on_file observer failed", exc_info=True)
        return results


# ---------------------------------------------------------------------------
# Factory
# ---------------------------------------------------------------------------


def build_agent(
    *,
    config_path: Path | None = None,
    verify_root: str | None = None,
    on_event: Callable[[str, dict], None] | None = None,
    memory_root: str | None = None,
    chroma_persist_dir: str | None = None,
) -> ProverAgent:
    """Construct a ready-to-use :class:`ProverAgent` from config.

    ``memory_root`` / ``chroma_persist_dir`` override the configured memory
    storage location. Parallel workers use this to point each agent stack at
    an *isolated* memory directory so concurrent processes never corrupt the
    shared memory store / Chroma DB.
    """

    llm_cfg_dict = settings.get_llm_config(config_path)
    paths_cfg = settings.get_paths_config(config_path)
    rocq_cfg = settings.get_rocq_mcp_config(config_path)
    idea_cfg = settings.get_idea_store_config(config_path)
    eval_cfg = settings.get_eval_config(config_path)
    skills_cfg = settings.get_skills_config(config_path)
    memory_cfg = settings.get_memory_config(config_path)
    chip_cfg = settings.get_chip_config(config_path)

    if memory_root:
        memory_cfg["root"] = memory_root
    if chroma_persist_dir:
        memory_cfg["chroma_persist_dir"] = chroma_persist_dir

    if verify_root:
        paths_cfg["verify_root"] = verify_root
        if not idea_cfg.get("root"):
            idea_cfg["root"] = str(Path(verify_root) / "proof_ideas")

    vr = paths_cfg.get("verify_root") or "."
    project = VerificationProject(
        verify_root=Path(vr),
        sl_dir=Path(paths_cfg.get("sl_dir", "") or ""),
        coq_logic_prefix=paths_cfg.get("coq_logic_prefix", "")
        or Path(vr).name.replace(" ", "_"),
        strategy_coq_prefix=paths_cfg.get("strategy_coq_prefix", "") or "",
        coqbin=paths_cfg.get("coqbin", "") or "",
        compile_timeout=int(eval_cfg.get("compile_timeout", 600)),
    )
    pipeline = VerifyPipeline(project)

    llm_kwargs = {k: v for k, v in llm_cfg_dict.items() if v is not None}
    idea_llm_cfg = LLMConfig(**llm_kwargs)
    prove_llm_cfg = LLMConfig(**llm_kwargs)

    registry: SkillRegistry | None = None
    if skills_cfg.get("enabled", True):
        try:
            registry = SkillRegistry.from_dirs(
                skills_cfg.get("dirs", []),
                on_error="warn" if skills_cfg.get("tolerate_broken") else "raise",
            )
            log.info(
                "loaded %d skill(s) from %s",
                len(registry),
                skills_cfg.get("dirs", []),
            )
        except Exception as e:
            log.error("skill registry failed to load: %s", e, exc_info=True)
            if not skills_cfg.get("tolerate_broken"):
                raise
            registry = None

    budget = BudgetSettings(
        hard_token_cap=int(skills_cfg.get("hard_token_cap", 50000)),
        per_skill_cap=int(skills_cfg.get("per_skill_cap", 12000)),
        listing_desc_chars=int(skills_cfg.get("listing_desc_chars", 250)),
        include_listing=bool(skills_cfg.get("include_listing", True)),
    )
    idea_agent = IdeaAgent(idea_llm_cfg, registry=registry, budget=budget)
    prove_agent = ProveAgent(prove_llm_cfg, registry=registry, budget=budget)
    decomposer = (
        Decomposer(LLMConfig(**llm_kwargs), registry=registry, budget=budget)
        if chip_cfg.get("enabled")
        else None
    )

    store_root = idea_cfg.get("root") or str(Path(vr) / "proof_ideas")
    store = IdeaStore(store_root)
    memory_manager = MemoryManager(memory_cfg) if memory_cfg.get("enabled", True) else None

    return ProverAgent(
        idea_agent=idea_agent,
        prove_agent=prove_agent,
        pipeline=pipeline,
        idea_store=store,
        rocq_config=rocq_cfg,
        eval_config=eval_cfg,
        memory_manager=memory_manager,
        on_event=on_event,
        decomposer=decomposer,
        chip_config=chip_cfg,
    )
