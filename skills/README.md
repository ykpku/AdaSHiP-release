# AdaSHiP skills

This directory holds **modular knowledge cards** that the agents can pull
into their prompts on demand. The system implements four-stage progressive
disclosure modelled after Claude Code's skill mechanism, but adapted for the
stateless, per-call nature of `idea-agent` / `prove-agent`.

## Layout

```
skills/
├── idea/        # planning knowledge for IdeaAgent (architect agent)
├── idea-judge/  # step evaluation / diagnosis for IdeaAgent
├── prove/       # tactic-level knowledge for ProveAgent (action agent)
└── decompose/   # proof-skeleton construction for the hierarchical mode
```

Every skill lives in its own subdirectory containing `SKILL.md` (and
optionally a `resources/` folder). The directory layout above is **only a
filesystem convention**; the per-agent routing is determined by the
`agents:` field in each `SKILL.md`'s frontmatter.

## Frontmatter schema

```yaml
---
name: tactics-sep-logic           # globally unique (auto-derived from path if omitted)
description: 一句话简介，进入 listing
agents: [idea-plan, idea-judge, prove]   # default: all three
when_to_use: |                    # optional — shown when triggered
  详细的“何时使用”说明
triggers:
  - type: goal_pattern
    pattern: "\\|--"
    priority: 10
  - type: step_keyword
    pattern: "分离逻辑|sep_apply"
    priority: 7
  - type: error_pattern
    pattern: "Cannot find"
    priority: 12
  - type: retry_threshold
    threshold: 2
    priority: 8
  - type: tactic_history
    pattern: "induction"
    priority: 5
  - type: always
    priority: 1
resources:
  - lemma-search-strategy.md      # whitelisted file in ./resources/
priority_base: 5
estimated_tokens: 0               # 0 → measured at load time
---

<markdown body>
```

### Trigger types

| type              | matches against                              |
|-------------------|----------------------------------------------|
| `goal_pattern`    | regex on the current rocq-mcp goal text      |
| `error_pattern`   | regex on the last rocq-mcp / parser error    |
| `step_keyword`    | regex on the idea-agent step's NL fields     |
| `tactic_history`  | regex on recent submitted tactics            |
| `retry_threshold` | activates when retry_count >= `threshold`    |
| `always`          | unconditional (use sparingly)                |

Patterns shorter than 2 chars or matching `"" / . / .+ / .*` are rejected
at load time as a defence against trigger pollution.

## Available agents

* `idea-plan` — `IdeaAgent.generate_plan` / `_extend_plan`
* `idea-judge` — `IdeaAgent.evaluate`
* `prove` — `ProveAgent.next_tactic`

A skill can opt into any subset.

## Budgeting

AdaSHiP runs in **100% budget mode**: every triggered skill is
included by default. Two safety nets exist:

* `BudgetSettings.hard_token_cap` (default 50,000) — total prompt size cap
* `BudgetSettings.per_skill_cap` (default 12,000) — single skill size cap

These can be overridden via `skills.hard_token_cap` /
`skills.per_skill_cap` in `config.yaml`.

## Progressive disclosure stages

1. **Stage 1 — listing**: every call shows the `name + description` of all
   skills available to the active agent.
2. **Stage 2 — automatic activation**: the registry evaluates triggers
   against `ExecutionState` and injects matched skills' bodies.
3. **Stage 3 — explicit load**: agents may emit `<load_skill name="..."/>`;
   the orchestrator force-loads the named skill on the next turn.
4. **Stage 4 — resource fetch**: agents may emit
   `<load_resource skill="..." file="..."/>`; the orchestrator reads the
   declared resource file and injects it on the next turn.

## Pitfalls and how this implementation avoids them

* **Budget runaway** — `hard_token_cap` and `per_skill_cap` ceilings even
  in 100% mode; oversized skills are dropped with a structured note.
* **Repeat triggers** — `Orchestrator` tracks `session_loaded_skills`
  per theorem and tags repeated activations with `[已激活·提醒]` so the
  model and operators can spot churn quickly.
* **Trigger pollution** — overly-broad regex are refused at load time;
  unit tests under `tests/` exercise both positive and negative cases.
* **Skill name conflicts** — globally unique `name` field; `register()`
  raises `SkillConflictError` on collision.
* **Lazy vs eager** — bodies are eagerly loaded once at startup, so we
  avoid threading locks and surprises when one agent is mid-call while
  another tries to read.
