# AdaSHiP

**AdaSHiP: An Adaptive Skeleton-Checked Hierarchical Proving Agent for Operating-System Verification Conditions**

[中文说明](README.zh-CN.md)

AdaSHiP is an LLM-based agent that proves Rocq/Coq verification conditions
(VCs) produced by separation-logic program verification, with a focus on
context-heavy operating-system VCs (for example, the OpenHarmony LiteOS-M
kernel VCs of LOS-VeriBench). Instead of generating a whole proof and reading
`coqc` errors, AdaSHiP proves interactively through
[rocq-mcp](https://github.com/LLM4Rocq/rocq-mcp), one proof step at a time,
under an explicit and revisable plan.

## Method overview

The core of AdaSHiP is a **recursive proving unit** with two modes, chosen per
goal by an LLM **triager**:

- **Direct mode.** The **architect agent** drafts a step-by-step natural-language
  proof plan. The **action agent** turns the current plan step into tactics
  according to the live Rocq proof state. After every step the architect agent
  compares the expected and the actual state and decides to advance, revise the
  plan, let the action agent retry, or roll back to an earlier step.
- **Hierarchical mode.** For hard goals the architect agent emits a proof
  **skeleton**: a real tactic script whose sub-obligations are
  `assert (Hk : P) by admit.` holes. Rocq must accept the skeleton (closing all
  goals with the holes admitted) before any hole is attempted, so the interface
  of every subtheorem and the way they recombine are machine-checked. Each hole
  is then handed to a new proving unit, which again triages between the two
  modes, up to a bounded depth. Holes are proved in parallel and every proved
  hole is persisted immediately.
- **Pattern memory and lemma retrieval.** AdaSHiP distils *plan patterns*,
  *failure patterns* and *lemma knowledge* from finished proofs and reuses them
  across VCs of the same module, and it retrieves lemmas and definitions with
  Rocq `Search` queries against the live session.

A theorem only counts as proved when the final script ends in `Qed`, contains
no `admit`/`Admitted`, and the file re-compiles with `coqc`.

### Paper terms and code names

The code base predates the paper's terminology. The table maps the two.

| Paper | Code |
|-------|------|
| Mode triager | `Decomposer.triage` (`agents/decomposer.py`) |
| Architect agent (planning, diagnosis) | `IdeaAgent` (`agents/idea_agent.py`), skills `idea`, `idea-judge` |
| Architect agent (skeleton generation) | `Decomposer.propose_skeleton`, skill `decompose` |
| Action agent | `ProveAgent` (`agents/prove_agent.py`), skill `prove` |
| Proving unit, direct mode loop, rollback | `Orchestrator._prove_theorem` (`agents/orchestrator.py`) |
| Hierarchical mode | "CHiP": `Orchestrator._prove_theorem_chip`, `_verify_skeleton`, `_solve_hole`, `_decompose_hole`; config section `chip` |
| Pattern memory | `memory/` (`proof_pattern`, `failure_pattern`, `lemma_knowledge` cards) |
| `Search`-based lemma retrieval | `rocq_query` tool (`tools/coq_tools.py`) and query handling in the orchestrator |

## Requirements

- Python 3.11 or newer
- Coq/Rocq with `coqc`, and `pet` from [coq-lsp](https://github.com/ejgallego/coq-lsp)
  (developed with Coq 8.18 and coq-lsp 0.2.3). `coqc`/`pet` must be the same
  build that compiled the target project's `.vo` files.
- [rocq-mcp](https://github.com/LLM4Rocq/rocq-mcp)
- An OpenAI-compatible or Anthropic LLM endpoint
- The target verification project and its toolchain (for LOS-VeriBench: the
  QCP `verificationtool` with `SeparationLogic`, `AUXLib`, ...)

## Installation

```bash
git clone <this-repo> AdaSHiP && cd AdaSHiP
pip install -r requirements.txt

git clone https://github.com/LLM4Rocq/rocq-mcp.git
pip install -e ./rocq-mcp
which rocq-mcp pet coqc     # all three must resolve
```

`mcp_client/_pytanque_compat/` is injected into the rocq-mcp subprocess
automatically; it patches a `Position` serialisation mismatch between
pytanque 0.2.2 and pet >= 0.2.3.

## Configuration

```bash
cp config.example.yaml config.yaml
export LLM_API_KEY=...        # or DEEPSEEK_API_KEY
```

Then edit `config.yaml`, at least:

- `llm.*`: endpoint, model and format (`openai` or `claude`). The template uses
  DeepSeek-V4-Pro and includes commented examples for other providers.
- `paths.verify_root`, `paths.verificationtool_root`, `paths.coq_logic_prefix`:
  the project to prove and its toolchain.
- `rocq_mcp.command` / `rocq_mcp.env`, if `rocq-mcp` or `pet` are not on `PATH`.
- `parallel.workers`: every worker runs its own `pet` process that loads the
  whole project, so size it to your machine.

The `eval` and `chip` values in the template are the settings used in the paper.

Resolution order, highest first:

1. Environment variables: `LLM_API_KEY` / `DEEPSEEK_API_KEY` for the key, and
   `PROVER_<SECTION>_<KEY>` for any setting (for example `PROVER_PARALLEL_WORKERS=8`).
2. `config.local.yaml` next to the selected config file (git-ignored; a good
   place for per-machine paths or secrets).
3. The file passed with `--config`, else `~/.prover-agent/config.yaml`.
4. Built-in defaults in `config/settings.py`.

`${VAR}` references inside YAML values are expanded from the environment.
API keys should never be committed; `config.yaml` and `config.local.yaml` are
git-ignored.

## Expected project layout

```
<verify_root>/
├── _CoqProject                       # logical prefix, e.g. -R . LOS_Verify
├── lib/*.v
└── VC/
    ├── strategy_proof/
    │   ├── <name>_strategy_goal.v
    │   └── <name>_strategy_proof.v   # strategy VCs (Admitted lemmas)
    └── code_proof/**/
        ├── <func>_goal.v
        ├── <func>_proof_auto.v
        └── <func>_proof_manual*.v    # code VCs (Admitted lemmas)
```

Every lemma still ending in `Admitted.` in a `*_strategy_proof.v` or
`*_proof_manual*.v` file is a proof target.

## Usage

### Batch proving

```bash
python run.py --config config.yaml --dry-run          # list pending files
python run.py --config config.yaml --report out.json  # prove everything
```

| Option | Description |
|--------|-------------|
| `--config <file>` | Configuration file |
| `--verify-root <dir>` | Override `paths.verify_root` |
| `--func <name>` | Only `<name>_proof_manual.v` (or `strategy/<name>`) |
| `--file <abs-path>` | A single proof file |
| `--parallel N` | Number of parallel proving stacks (overrides `parallel.workers`) |
| `--theorem-timeout S` | Wall-clock seconds per theorem attempt (overrides `eval.theorem_timeout`) |
| `--skip-prebuild` | Reuse existing `.vo` files |
| `--stop-on-failure` | Stop at the first failing file |
| `--report out.json` | Structured per-file / per-theorem results |
| `--log-file <file>` | Structured run log (default `<report>.log`) |
| `--no-progress` | Disable the live progress bar |
| `-v` | Verbose logging |

Before proving, the dependencies (`lib/*.v`, strategy goals, `<func>_goal.v`,
`<func>_proof_auto.v`) are compiled once by the parent process. With
`parallel.two_phase: true`, all strategy files are proved first, their `.vo`
files are rebuilt, and then the code files are proved against the proved
strategy lemmas.

### Interactive CLI

```bash
python cli.py --config config.yaml
```

```
adaship> list                       # pending files and Admitted theorems
adaship> prove <func> [theorem]
adaship> show <func> [theorem]      # stored proof plan
adaship> prove-all
adaship> config                     # resolved configuration (key redacted)
adaship> verbose on|off
adaship> exit
```

## Outputs

- **Proofs** are written back into the `.v` file, replacing `Admitted.` with
  `Proof. ... Qed.`, only after all theorems of the file are finished and the
  Rocq session is closed. A final `coqc` run checks the file; a theorem the
  compiler rejects is reset to `Admitted.` and re-proved
  (`eval.max_final_compile_repairs`), so the file on disk always compiles.
- **Proof plans** are stored as editable Markdown under
  `<verify_root>/proof_ideas/<func>/<theorem>.md`, including the step history,
  the skeleton and its holes, and a machine-readable JSON block. Interrupted
  runs resume from these files, reusing already proved holes.
- **Reports**: `--report` writes a JSON summary; structured events such as
  `chip.triage`, `chip.skeleton_verified`, `chip.hole_done`, `chip.salvage`
  and `chip.done` are logged during the run.

## Pattern memory

Memory lives under `memory.root` (default `~/.prover-agent/memory`) and starts
empty. While proving, AdaSHiP writes candidate cards (proof patterns, failure
patterns, lemma knowledge), indexes lemma knowledge in SQLite/ChromaDB, and
attaches relevant cards to later prompts. Parallel workers use isolated copies
that are merged back at the end (`parallel.merge_memory_back`). Candidates can
be reviewed with:

```bash
python memory_admin.py --config config.yaml list-pending
python memory_admin.py --config config.yaml promote <memory-id> --confidence 7.5
python memory_admin.py --config config.yaml reject <memory-id> --reason "too vague"
```

Set `memory.enabled: false` to run without memory.

## Skills

`skills/*/SKILL.md` are the domain-knowledge cards and prompt fragments of the
agents (planning templates, tactic guides, skeleton rules, reference proofs).
They are loaded by progressive disclosure and routed to agents through their
front matter; see [`skills/README.md`](skills/README.md). Most skill text and
part of the prompts are in Chinese; they are released exactly as used in the
experiments because translating them would change the agents' behaviour.

## Repository layout

```
agent.py                 build_agent() and the top-level facade
run.py                   batch entry point
cli.py                   interactive REPL
memory_admin.py          memory review CLI
agents/
  orchestrator.py        proving unit: direct loop, rollback, hierarchical mode, write-back
  idea_agent.py          architect agent: plan, evaluate, revise
  prove_agent.py         action agent: next tactic
  decomposer.py          triage, skeleton proposal / parsing / assembly
core/                    skill loading, prompt budgeting, telemetry
config/settings.py       layered configuration and defaults
mcp_client/              rocq-mcp stdio client and pytanque compatibility shim
pipeline/                coqc pipeline, prebuild, parallel runner, progress bar
memory/                  pattern memory store, retrieval, extraction, maintenance
storage/idea_store.py    proof plan / goal-tree persistence
tools/                   LLM client, Coq, file and proof utilities
knowledge/               optional ChromaDB vector store
skills/                  agent skills
tests/                   unit tests (no Coq or LLM needed)
```

## Tests

```bash
python -m pytest tests
```

The unit tests mock Rocq and the LLM and run in about a second.

## License

Apache License 2.0, see [LICENSE](LICENSE). Copyright 2026 YANGKAI, ZGCLAB.
