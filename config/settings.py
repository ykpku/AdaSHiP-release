"""
Global configuration for AdaSHiP.

Supports nested YAML config structure mirroring verify-agent, so the same
file can drive both tools when iterating on a shared verification project.

Override priority:
  1. Environment variables (LLM_API_KEY, WONDATA_API_KEY, DEEPSEEK_API_KEY, PROVER_*)
  2. Local YAML override (config.local.yaml next to the selected config file)
  3. YAML config file (--config flag or ~/.prover-agent/config.yaml)
  4. Built-in defaults
"""
from __future__ import annotations

import os
import re
from pathlib import Path
from typing import Any

import yaml

_CFG_DIR = Path.home() / ".prover-agent"
_CFG_FILE = _CFG_DIR / "config.yaml"
_ENV_REF_RE = re.compile(r"\$\{([A-Za-z_][A-Za-z0-9_]*)\}")


_DEFAULTS: dict[str, Any] = {
    # ---- LLM ---------------------------------------------------------------
    "llm.api_key": "",
    "llm.api_base": "https://api.deepseek.com",
    "llm.api_format": "openai",               # "openai" | "claude"
    "llm.model": "deepseek-chat",
    "llm.temperature": 0.2,
    "llm.max_tokens": 8192,
    "llm.llm_timeout": 600,
    "llm.thinking": None,
    "llm.reasoning_effort": "",
    "llm.extra_body": {},
    "llm.system_role": "system",          # "system" | "developer" for OpenAI-compatible APIs

    # ---- Project paths (match verify-agent so configs are shareable) -------
    # Root of the verification project. The agent prove every
    # ``VC/code_proof/<func>_proof_manual.v`` under this tree.
    "paths.verify_root": "",
    # Legacy (1.0) QCP + SeparationLogic toolchain.
    "paths.verificationtool_root": "",
    "paths.sl_dir": "",          # auto-derived if empty
    "paths.coqbin": "",
    # Coq logic prefix used by the project's _CoqProject (e.g. LOS_Verify).
    # Derived from ``verify_root`` directory name if not set.
    "paths.coq_logic_prefix": "",
    # Strategy prefix — defaults to ``<coq_logic_prefix>.VC.strategy``.
    "paths.strategy_coq_prefix": "",

    # ---- Output ------------------------------------------------------------
    "output.output_dir": str(Path.cwd() / "output"),

    # ---- ChromaDB (optional RAG over existing proofs) ----------------------
    "chroma.persist_dir": str(_CFG_DIR / "chroma_db"),
    "chroma.collection": "coq_proofs",
    "chroma.embedding_model": "text-embedding-3-small",

    # ---- Long-lived proof memory ------------------------------------------
    "memory.enabled": True,
    "memory.root": str(_CFG_DIR / "memory"),   # global memory, shared across projects
    "memory.prefetch_enabled": True,            # async, never blocks proof loop
    "memory.extraction_enabled": True,          # write pending candidates after theorem runs
    "memory.auto_candidates": True,
    "memory.initial_confidence": 5.0,           # 0-10
    "memory.max_attachment_chars": 16000,
    "memory.maintenance_enabled": True,
    "memory.decay_delta": 0.1,

    # ---- rocq-mcp server (MCP stdio transport) ----------------------------
    # Command to launch rocq-mcp. Usually just "rocq-mcp" if installed via
    # ``uv pip install -e /path/to/rocq-mcp``. You can also use
    # ``uv run --project /path/to/rocq-mcp rocq-mcp`` if you'd rather keep
    # rocq-mcp in its source tree.
    "rocq_mcp.command": "rocq-mcp",
    "rocq_mcp.args": [],                # extra CLI args
    "rocq_mcp.env": {},                 # extra env vars to pass through
    "rocq_mcp.startup_timeout": 30,     # seconds to wait for initialize
    "rocq_mcp.request_timeout": 120,    # seconds per tool call
    "rocq_mcp.pet_timeout": 60,         # ROCQ_PET_TIMEOUT for interactive tools

    # ---- Idea store -------------------------------------------------------
    # Where to persist natural-language proof strategies produced by the
    # idea-agent. Defaults to ``<verify_root>/proof_ideas`` so ideas live
    # alongside the verification project.
    "idea_store.root": "",              # auto-derived if empty

    # ---- Eval / runtime caps ----------------------------------------------
    "eval.compile_timeout": 600,
    "eval.max_iterations": 30,           # per-theorem overall step budget
    "eval.stall_limit": 2,               # read-only iterations tolerated in a row
    "eval.max_tactic_retries": 4,        # per-step: how many times prove-agent may retry
    "eval.max_idea_revisions": 3,        # per-step: how many times idea-agent may revise
    "eval.max_steps_per_theorem": 60,    # hard cap on rocq_check calls per theorem
    # Cross-step rollback trigger: after this many consecutive replan rounds
    # without the proof state advancing, the orchestrator rewinds to before the
    # step that collapsed the state (instead of grinding to per-step exhaustion).
    "eval.rollback_stuck_threshold": 4,
    # Maximum number of rollbacks allowed per theorem. Rollback was originally
    # one-shot; allowing a few rounds lets the prover recover when a replan
    # after a rollback walks into another dead end. Bounded to guarantee
    # termination. 0 disables rollback entirely.
    "eval.max_rollbacks": 3,
    # Per-theorem wall-clock budget in seconds. 0 (default) disables it.
    # When > 0, a theorem whose cumulative proving time exceeds this limit is
    # aborted and reported as failed. Checked between proof steps.
    "eval.theorem_timeout": 0,
    # Final batch compile re-prove attempts. After rocq-mcp reports a theorem
    # as completed and the proof is written back, coqc may still reject the
    # file (incomplete proof, duplicated tail, leaked admit, ...). The failing
    # theorem's proof body is reset to a bare Admitted and re-proved from
    # scratch up to this many times. Beyond the budget (or with 0) broken
    # theorems are still rolled back to Admitted so the file always compiles.
    "eval.max_final_compile_repairs": 1,

    # ---- Parallel proving --------------------------------------------------
    # When ``parallel.workers`` > 1, the batch runner partitions the pending
    # proof files into N buckets and runs one fully independent agent stack
    # (its own rocq-mcp subprocess + isolated memory) per bucket in parallel.
    "parallel.enabled": False,
    "parallel.workers": 1,               # N: number of parallel agent stacks
    # Seed each worker's isolated memory directory by copying the shared base
    # memory (markdown cards + lemma SQLite) so workers still benefit from
    # previously-learned memory. Writes stay isolated per worker to avoid
    # multi-process corruption of the shared store / chroma DB.
    "parallel.seed_memory": True,
    # Two-phase scheduling: prove all *_strategy_proof.v in parallel FIRST,
    # rebuild their .vo, then prove the code *_proof_manual.v in parallel.
    # Code goals Require the strategy modules, so this guarantees manual proofs
    # see fully-proven (not Admitted) strategy lemmas.
    "parallel.two_phase": True,
    # After all phases finish, merge each worker's newly-learned markdown
    # memory cards back into the shared base store (deduped on next startup).
    "parallel.merge_memory_back": True,

    # ---- Logging -----------------------------------------------------------
    # chromadb's default embedding function (all-MiniLM-L6-v2) prints
    # "WARNING: No ONNX providers provided, defaulting to available providers:
    # [...]" the first time it runs. This is harmless noise. When True we raise
    # the level of *only that one logger* so the line is suppressed; all other
    # logging is untouched. Set to False to let the warning through.
    "logging.mute_onnx_provider_warning": True,

    # ---- Skills (progressive disclosure) ----------------------------------
    # Discovery roots scanned for SKILL.md. Defaults to the repo-bundled
    # "<repo>/skills" directory + an optional user override.
    "skills.dirs": [],                    # list of paths; auto-filled below
    "skills.enabled": True,
    # 100% budget mode: caps act as safety nets only (very generous).
    "skills.hard_token_cap": 50000,
    "skills.per_skill_cap": 12000,
    "skills.listing_desc_chars": 250,
    "skills.include_listing": True,
    # If True, Skill load errors during scan are downgraded to warnings;
    # otherwise they raise. False is recommended for CI.
    "skills.tolerate_broken": False,
}


def _flatten_dict(d: dict, parent_key: str = "", sep: str = ".") -> dict:
    items: list[tuple[str, Any]] = []
    for k, v in d.items():
        new_key = f"{parent_key}{sep}{k}" if parent_key else k
        if isinstance(v, dict):
            items.extend(_flatten_dict(v, new_key, sep).items())
        else:
            items.append((new_key, v))
    return dict(items)


def _expand_env_refs(value: Any) -> Any:
    """Expand ``${ENV_VAR}`` references in YAML string values."""

    if isinstance(value, str):
        return _ENV_REF_RE.sub(lambda m: os.environ.get(m.group(1), ""), value)
    if isinstance(value, list):
        return [_expand_env_refs(v) for v in value]
    if isinstance(value, dict):
        return {k: _expand_env_refs(v) for k, v in value.items()}
    return value


def _unflatten_prefix(cfg: dict, prefix: str) -> dict:
    """Rebuild a nested dict from flattened ``prefix.*`` config keys.

    The settings loader flattens YAML so ``llm.extra_body.thinking.type`` is
    easy to override via ``PROVER_...`` env vars. Some provider-specific fields
    (DeepSeek's ``extra_body`` in particular) must still be sent as a nested
    JSON object, so this helper restores that shape at the boundary.
    """
    base = cfg.get(prefix)
    out: dict[str, Any] = dict(base) if isinstance(base, dict) else {}
    dotted = prefix + "."
    for key, value in cfg.items():
        if not key.startswith(dotted):
            continue
        path = key[len(dotted) :].split(".")
        cur = out
        for part in path[:-1]:
            nxt = cur.get(part)
            if not isinstance(nxt, dict):
                nxt = {}
                cur[part] = nxt
            cur = nxt
        cur[path[-1]] = value
    return out


def _optional_float(value: Any) -> float | None:
    """Parse a float that may be explicitly disabled.

    ``null``/``None``/``"none"``/``""`` mean "omit this parameter from the LLM
    request entirely" (some gateway models reject e.g. ``temperature`` with an
    HTTP 400). Any other value keeps the previous ``float(...)`` behaviour.
    """
    if value is None:
        return None
    if isinstance(value, str) and value.strip().lower() in {"", "none", "null"}:
        return None
    return float(value)


def _load_yaml_file(path: Path) -> dict:
    if not path.exists():
        return {}
    with open(path) as f:
        nested = yaml.safe_load(f) or {}
        nested = _expand_env_refs(nested)
        return _flatten_dict(nested)


def _local_config_path(config_path: Path | None = None) -> Path:
    cfg_file = config_path or _CFG_FILE
    return cfg_file.with_name("config.local.yaml")


def _load_yaml_config(config_path: Path | None = None) -> dict:
    cfg_file = config_path or _CFG_FILE
    cfg = _load_yaml_file(cfg_file)
    # Per-machine secrets and overrides live here. This lets users avoid
    # environment variables without placing API keys in the shared config file.
    cfg.update(_load_yaml_file(_local_config_path(config_path)))
    return cfg


def _derive_paths(cfg: dict) -> None:
    """Fill in auto-derived path defaults in-place."""
    vt = cfg.get("paths.verificationtool_root", "") or ""
    if not cfg.get("paths.sl_dir"):
        cfg["paths.sl_dir"] = f"{vt}/SeparationLogic/" if vt else ""

    vr = cfg.get("paths.verify_root", "") or ""
    if not cfg.get("paths.coq_logic_prefix") and vr:
        cfg["paths.coq_logic_prefix"] = Path(vr).name or ""

    cqp = cfg.get("paths.coq_logic_prefix", "") or ""
    if not cfg.get("paths.strategy_coq_prefix") and cqp:
        cfg["paths.strategy_coq_prefix"] = f"{cqp}.VC.strategy"

    if not cfg.get("idea_store.root") and vr:
        cfg["idea_store.root"] = str(Path(vr) / "proof_ideas")

    if not cfg.get("memory.root"):
        cfg["memory.root"] = str(_CFG_DIR / "memory")


def get(key: str, config_path: Path | None = None) -> Any:
    env_key = f"PROVER_{key.upper().replace('.', '_')}"
    if env_key in os.environ:
        return os.environ[env_key]

    if key == "llm.api_key":
        for env in ("LLM_API_KEY", "WONDATA_API_KEY", "DEEPSEEK_API_KEY"):
            if os.environ.get(env):
                return os.environ[env]

    yaml_cfg = _load_yaml_config(config_path)
    if key in yaml_cfg:
        return yaml_cfg[key]

    return _DEFAULTS.get(key, "")


def get_all(config_path: Path | None = None) -> dict:
    cfg = dict(_DEFAULTS)
    cfg.update(_load_yaml_config(config_path))

    for key in list(cfg.keys()):
        env_key = f"PROVER_{key.upper().replace('.', '_')}"
        if env_key in os.environ:
            cfg[key] = os.environ[env_key]

    if not cfg.get("llm.api_key"):
        cfg["llm.api_key"] = os.environ.get(
            "LLM_API_KEY",
            os.environ.get("WONDATA_API_KEY", os.environ.get("DEEPSEEK_API_KEY", "")),
        )

    _derive_paths(cfg)
    return cfg


def get_llm_config(config_path: Path | None = None) -> dict:
    all_cfg = get_all(config_path)
    return {
        "api_key": all_cfg.get("llm.api_key", ""),
        "api_base": all_cfg.get("llm.api_base", ""),
        "api_format": all_cfg.get("llm.api_format", "openai"),
        "model": all_cfg.get("llm.model", ""),
        # ``temperature: null``（或写成字符串 "none"/"null"）表示请求体里完全
        # 不带 temperature —— 部分网关模型（如 claude-haiku）会对该参数报 400。
        "temperature": _optional_float(all_cfg.get("llm.temperature", 0.2)),
        "max_tokens": int(all_cfg.get("llm.max_tokens", 8192)),
        "timeout": int(all_cfg.get("llm.llm_timeout", 600)),
        "thinking": all_cfg.get("llm.thinking"),
        "reasoning_effort": str(all_cfg.get("llm.reasoning_effort", "") or ""),
        "extra_body": _unflatten_prefix(all_cfg, "llm.extra_body"),
        "system_role": all_cfg.get("llm.system_role", "system"),
    }


def get_paths_config(config_path: Path | None = None) -> dict:
    all_cfg = get_all(config_path)
    return {
        "verify_root": all_cfg.get("paths.verify_root", ""),
        "verificationtool_root": all_cfg.get("paths.verificationtool_root", ""),
        "sl_dir": all_cfg.get("paths.sl_dir", ""),
        "coqbin": all_cfg.get("paths.coqbin", ""),
        "coq_logic_prefix": all_cfg.get("paths.coq_logic_prefix", ""),
        "strategy_coq_prefix": all_cfg.get("paths.strategy_coq_prefix", ""),
    }


def get_chroma_config(config_path: Path | None = None) -> dict:
    all_cfg = get_all(config_path)
    return {
        "persist_dir": all_cfg.get("chroma.persist_dir", str(_CFG_DIR / "chroma_db")),
        "collection": all_cfg.get("chroma.collection", "coq_proofs"),
        "embedding_model": all_cfg.get("chroma.embedding_model", "text-embedding-3-small"),
    }


def get_memory_config(config_path: Path | None = None) -> dict:
    all_cfg = get_all(config_path)
    return {
        "enabled": bool(all_cfg.get("memory.enabled", True)),
        "root": all_cfg.get("memory.root", ""),
        "prefetch_enabled": bool(all_cfg.get("memory.prefetch_enabled", True)),
        "extraction_enabled": bool(all_cfg.get("memory.extraction_enabled", True)),
        "auto_candidates": bool(all_cfg.get("memory.auto_candidates", True)),
        "initial_confidence": float(all_cfg.get("memory.initial_confidence", 5.0)),
        "max_attachment_chars": int(all_cfg.get("memory.max_attachment_chars", 16000)),
        "maintenance_enabled": bool(all_cfg.get("memory.maintenance_enabled", True)),
        "decay_delta": float(all_cfg.get("memory.decay_delta", 0.1)),
        # Extra .v source trees searched when materialising lemma-knowledge cards.
        "source_roots": [
            p for p in [all_cfg.get("paths.verificationtool_root", "") or ""] if p
        ],
        # First version reuses the existing Chroma collection for lemma knowledge.
        "chroma_persist_dir": all_cfg.get("chroma.persist_dir", str(_CFG_DIR / "chroma_db")),
        "chroma_collection": all_cfg.get("chroma.collection", "coq_proofs"),
        "mute_onnx_provider_warning": bool(
            all_cfg.get("logging.mute_onnx_provider_warning", True)
        ),
    }


def get_logging_config(config_path: Path | None = None) -> dict:
    all_cfg = get_all(config_path)
    return {
        "mute_onnx_provider_warning": bool(
            all_cfg.get("logging.mute_onnx_provider_warning", True)
        ),
    }


def get_eval_config(config_path: Path | None = None) -> dict:
    all_cfg = get_all(config_path)
    return {
        "compile_timeout": int(all_cfg.get("eval.compile_timeout", 600)),
        "max_iterations": int(all_cfg.get("eval.max_iterations", 30)),
        "stall_limit": int(all_cfg.get("eval.stall_limit", 2)),
        "max_tactic_retries": int(all_cfg.get("eval.max_tactic_retries", 4)),
        "max_idea_revisions": int(all_cfg.get("eval.max_idea_revisions", 3)),
        "max_steps_per_theorem": int(all_cfg.get("eval.max_steps_per_theorem", 60)),
        "theorem_timeout": float(all_cfg.get("eval.theorem_timeout", 0) or 0),
        "max_final_compile_repairs": int(
            all_cfg.get("eval.max_final_compile_repairs", 1)
        ),
        "rollback_stuck_threshold": int(
            all_cfg.get("eval.rollback_stuck_threshold", 4)
        ),
        "max_rollbacks": int(all_cfg.get("eval.max_rollbacks", 3)),
    }


def get_chip_config(config_path: Path | None = None) -> dict:
    """CHiP (Contract-checked Hierarchical Proving) settings.

    ``enabled`` gates the whole decomposition path; when off, proving behaves
    exactly like the legacy linear loop.
    """
    all_cfg = get_all(config_path)
    return {
        "enabled": bool(all_cfg.get("chip.enabled", False)),
        # Skip triage and always decompose (useful for evaluating CHiP on a
        # timeout set where every theorem is known to be hard).
        "force_decompose": bool(all_cfg.get("chip.force_decompose", False)),
        # Skeleton proposal → parse → verify retries before giving up. The
        # "compiles with every hole admitted" check is the linchpin of the
        # whole method, so give the decomposer several chances to self-correct
        # (early attempts are often lost to format slips before a real
        # compile error is even reached).
        "max_skeleton_attempts": int(all_cfg.get("chip.max_skeleton_attempts", 6)),
        # Recursive re-decomposition depth for a failing hole (0 = never). A
        # failing hole is split again into a nested verified sub-skeleton;
        # depth 2 turns "big goal → small goals → tiny goals" and is the main
        # resilience knob against hard subgoals.
        "max_depth": int(all_cfg.get("chip.max_depth", 2)),
        # Per-hole focused-loop budgets. A hole is a small subgoal, but may
        # still need a couple of lemma-search rounds before its tactic, so keep
        # some head-room; genuinely hard holes escalate to re-decomposition
        # rather than grinding here.
        "hole_max_steps": int(all_cfg.get("chip.hole_max_steps", 60)),
        "hole_max_retries": int(all_cfg.get("chip.hole_max_retries", 8)),
        # Idea-revision (replan) budget inside one hole's full-system proof.
        "hole_max_revisions": int(all_cfg.get("chip.hole_max_revisions", 3)),
        # Discharge each hole with the full proving system (idea-agent plan →
        # prove-agent tactic → judge → replan/rollback, with skills/memory and
        # search dedup) instead of the legacy lightweight focused loop.
        "full_prover_holes": bool(all_cfg.get("chip.full_prover_holes", True)),
        # Full-recursive mode: every subtheorem (hole) first re-enters the
        # same LLM triage as its parent goal, which decides per subtheorem
        # between direct proving and nested skeleton decomposition, instead
        # of always trying direct proving first and decomposing on failure.
        "triage_holes": bool(all_cfg.get("chip.triage_holes", True)),
        # Solve independent skeleton holes concurrently; each worker thread
        # owns a dedicated rocq-mcp session.
        "parallel_holes": bool(all_cfg.get("chip.parallel_holes", True)),
        "hole_workers": max(1, int(all_cfg.get("chip.hole_workers", 4) or 1)),
        # Seed each hole's focused loop with an idea-agent plan.
        "plan_holes": bool(all_cfg.get("chip.plan_holes", True)),
        # Materialise each discharged hole as a lemma_knowledge memory card.
        "persist_holes": bool(all_cfg.get("chip.persist_holes", True)),
        # Stop the goal tree at the first unsolved hole (else keep salvaging).
        "stop_on_first_hole_failure": bool(
            all_cfg.get("chip.stop_on_first_hole_failure", False)
        ),
    }


def get_parallel_config(config_path: Path | None = None) -> dict:
    all_cfg = get_all(config_path)
    return {
        "enabled": bool(all_cfg.get("parallel.enabled", False)),
        "workers": max(1, int(all_cfg.get("parallel.workers", 1) or 1)),
        "seed_memory": bool(all_cfg.get("parallel.seed_memory", True)),
        "two_phase": bool(all_cfg.get("parallel.two_phase", True)),
        "merge_memory_back": bool(all_cfg.get("parallel.merge_memory_back", True)),
    }


def get_rocq_mcp_config(config_path: Path | None = None) -> dict:
    all_cfg = get_all(config_path)
    # ``_flatten_dict`` recurses into every nested mapping, so a YAML block
    # like ``rocq_mcp: {env: {PATH: ...}}`` is stored under the flattened key
    # ``rocq_mcp.env.PATH`` and a plain lookup of ``rocq_mcp.env`` silently
    # returns {} — dropping the user's env overrides (e.g. the PATH needed for
    # rocq-mcp to find ``pet``).  Reassemble the env dict from flattened keys.
    _env_prefix = "rocq_mcp.env."
    env = {
        k[len(_env_prefix):]: v
        for k, v in all_cfg.items()
        if k.startswith(_env_prefix)
    }
    return {
        "command": all_cfg.get("rocq_mcp.command", "rocq-mcp"),
        "args": all_cfg.get("rocq_mcp.args", []) or [],
        "env": env or (all_cfg.get("rocq_mcp.env", {}) or {}),
        "startup_timeout": int(all_cfg.get("rocq_mcp.startup_timeout", 30)),
        "request_timeout": int(all_cfg.get("rocq_mcp.request_timeout", 120)),
        "pet_timeout": int(all_cfg.get("rocq_mcp.pet_timeout", 60)),
    }


def get_idea_store_config(config_path: Path | None = None) -> dict:
    all_cfg = get_all(config_path)
    return {
        "root": all_cfg.get("idea_store.root", ""),
    }


def get_skills_config(config_path: Path | None = None) -> dict:
    """Return the skills sub-config in dict form.

    Auto-fills ``skills.dirs`` with the repo-bundled ``skills/`` directory
    (next to this settings module) when the user hasn't configured anything.
    """
    all_cfg = get_all(config_path)
    dirs = all_cfg.get("skills.dirs") or []
    if isinstance(dirs, str):
        dirs = [dirs]
    if not dirs:
        # <repo>/skills (settings.py is at config/settings.py)
        bundled = Path(__file__).resolve().parents[1] / "skills"
        dirs = [str(bundled)]
    return {
        "enabled": bool(all_cfg.get("skills.enabled", True)),
        "dirs": [str(d) for d in dirs],
        "hard_token_cap": int(all_cfg.get("skills.hard_token_cap", 50000)),
        "per_skill_cap": int(all_cfg.get("skills.per_skill_cap", 12000)),
        "listing_desc_chars": int(all_cfg.get("skills.listing_desc_chars", 250)),
        "include_listing": bool(all_cfg.get("skills.include_listing", True)),
        "tolerate_broken": bool(all_cfg.get("skills.tolerate_broken", False)),
    }
