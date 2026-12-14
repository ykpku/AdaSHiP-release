"""Skill prompt assembly — turns a registry + state into a system prompt
suffix that is appended to each agent's base system message.

AdaSHiP uses **100% budget** rather than Claude Code's 1% model.
Concretely:

* All triggered skills are included by default — no priority-based
  truncation, no sampling.
* A ``hard_token_cap`` (very high, default 50,000) is still enforced as
  a *safety net* to prevent pathological skill bundles from blowing past
  context windows.
* Per-skill cap (``per_skill_cap`` default 12,000) discards individual
  skills that grew too large; this is independent of the hard cap.
* Each call returns the assembled text *and* a list of activated skill
  names so the orchestrator can log / track the session.

The formatter also hardens against the pitfalls flagged in the design
review:

* **Repeat triggers** — skills already activated earlier in the same
  theorem are still re-injected (each LLM call is independent and has
  no conversation memory) but the listing line is annotated so the
  model knows it has been told before. Set ``already_loaded`` to suppress
  body duplication when callers *do* maintain conversation history.
* **Trigger pollution** — handled at load time (see ``skill_loader``)
  and at runtime by the registry; this module just consumes results.
* **Skill name conflicts** — handled by ``SkillRegistry.register``.
* **Lazy vs eager** — bodies are eagerly loaded, no locks needed.
"""
from __future__ import annotations

import logging
import re
from dataclasses import dataclass, field
from typing import Iterable, Sequence

from core.skill_loader import SkillEntry, _approx_tokens
from core.skill_registry import (
    ActivatedSkill,
    ExecutionState,
    SkillRegistry,
)

log = logging.getLogger(__name__)

__all__ = [
    "PromptAssembly",
    "BudgetSettings",
    "build_listing_block",
    "assemble_system_prompt",
    "parse_load_directives",
    "LoadDirectives",
    "strip_load_directives",
]


# Defaults are intentionally generous — see module docstring for rationale.
DEFAULT_HARD_TOKEN_CAP = 50_000
DEFAULT_PER_SKILL_CAP = 12_000
DEFAULT_LISTING_DESC_CHARS = 250


@dataclass
class BudgetSettings:
    """Configurable knobs for prompt assembly.

    All defaults reflect the "100% budget" mode. Tighten any value to
    enforce a stricter ceiling.
    """

    hard_token_cap: int = DEFAULT_HARD_TOKEN_CAP
    per_skill_cap: int = DEFAULT_PER_SKILL_CAP
    listing_desc_chars: int = DEFAULT_LISTING_DESC_CHARS
    include_listing: bool = True
    listing_only_for_agent: bool = True


@dataclass
class PromptAssembly:
    """Result of :func:`assemble_system_prompt`."""

    text: str
    activated: tuple[str, ...] = ()
    skipped_for_budget: tuple[str, ...] = ()
    listing_skill_count: int = 0
    estimated_tokens: int = 0
    notes: tuple[str, ...] = field(default_factory=tuple)

    def __bool__(self) -> bool:  # pragma: no cover - convenience
        return bool(self.text)


# ---------------------------------------------------------------------------
# Listing
# ---------------------------------------------------------------------------


def build_listing_block(
    entries: Sequence[SkillEntry],
    *,
    desc_chars: int = DEFAULT_LISTING_DESC_CHARS,
    title: str = "可用 skill 清单（仅供查阅，未激活则不要使用其内容）",
) -> str:
    """Render a Markdown bullet list of skills with truncated descriptions."""
    if not entries:
        return ""
    lines = [f"## {title}"]
    for e in sorted(entries, key=lambda s: s.name):
        desc = e.description.strip()
        if len(desc) > desc_chars:
            desc = desc[: desc_chars - 1].rstrip() + "…"
        lines.append(f"- **{e.name}** — {desc}")
    lines.append(
        "若需要某个 skill 的完整内容，可在响应里加一行 "
        "`<load_skill name=\"...\"/>`，下一轮会自动注入。"
    )
    return "\n".join(lines)


# ---------------------------------------------------------------------------
# Assembly
# ---------------------------------------------------------------------------


def assemble_system_prompt(
    base_system: str,
    *,
    registry: SkillRegistry | None,
    state: ExecutionState,
    already_loaded: Iterable[str] = (),
    extra_force_load: Iterable[str] = (),
    extra_resources: Iterable[tuple[str, str]] = (),
    budget: BudgetSettings | None = None,
) -> PromptAssembly:
    """Compose the final system prompt for one LLM call.

    Parameters
    ----------
    base_system:
        The agent's hardcoded base system prompt (kept verbatim).
    registry:
        Loaded skill registry. ``None`` is allowed — the function then
        returns ``base_system`` unchanged.
    state:
        Execution snapshot used for trigger evaluation. Must have
        ``state.agent`` set (otherwise no skills are matched).
    already_loaded:
        Skill names that the orchestrator already showed earlier in
        this theorem session. Tagged in listing for analytics; bodies
        are still injected because each LLM call is independent.
    extra_force_load:
        Skill names the agent explicitly requested via
        ``<load_skill name="..."/>``. Always loaded if known to the
        registry, regardless of triggers (still respects budget caps).
    extra_resources:
        Iterable of ``(skill_name, file_name)`` resource files the
        orchestrator was asked to inject (typically materialised in the
        previous turn). They are appended after the skill body block.
    budget:
        Optional :class:`BudgetSettings`. ``None`` uses the 100%-mode
        defaults.
    """
    bs = budget or BudgetSettings()
    if registry is None or not state.agent:
        return PromptAssembly(
            text=base_system, estimated_tokens=_approx_tokens(base_system)
        )

    parts: list[str] = [base_system]
    notes: list[str] = []
    total_tokens = _approx_tokens(base_system)
    activated: list[str] = []
    skipped: list[str] = []
    already_set = {s for s in already_loaded if s}

    listing_count = 0
    if bs.include_listing:
        if bs.listing_only_for_agent:
            listing_entries = registry.for_agent(state.agent)
        else:
            listing_entries = registry.all_skills
        if listing_entries:
            listing = build_listing_block(
                listing_entries, desc_chars=bs.listing_desc_chars
            )
            if listing:
                parts.append(listing)
                total_tokens += _approx_tokens(listing)
                listing_count = len(listing_entries)

    matches = registry.match(state)
    forced_names = {n for n in extra_force_load if n}
    forced_entries: list[ActivatedSkill] = []
    for name in forced_names:
        if name in {a.entry.name for a in matches}:
            continue
        entry = registry.get(name)
        if entry is None:
            notes.append(f"force-load 跳过未知 skill: {name}")
            continue
        if not entry.applies_to(state.agent):
            notes.append(
                f"force-load 跳过 skill {name}（未声明 agent={state.agent}）"
            )
            continue
        forced_entries.append(
            ActivatedSkill(entry=entry, matched_triggers=(), score=999_999)
        )

    ordered = list(forced_entries) + matches  # forced wins ties
    for act in ordered:
        entry = act.entry
        if entry.estimated_tokens > bs.per_skill_cap:
            notes.append(
                f"skill {entry.name} 超过 per_skill_cap "
                f"({entry.estimated_tokens} > {bs.per_skill_cap})，跳过"
            )
            skipped.append(entry.name)
            continue
        if total_tokens + entry.estimated_tokens > bs.hard_token_cap:
            notes.append(
                f"skill {entry.name} 触碰 hard_token_cap "
                f"(当前 {total_tokens} + 该 skill {entry.estimated_tokens} > "
                f"{bs.hard_token_cap})，跳过"
            )
            skipped.append(entry.name)
            continue
        marker = "[已激活·提醒]" if entry.name in already_set else "[自动激活]"
        if act in forced_entries:
            marker = "[显式加载]"
        block = _render_skill_block(entry, marker=marker, act=act)
        parts.append(block)
        total_tokens += entry.estimated_tokens
        activated.append(entry.name)

    # Resources (already requested in a previous turn).
    for skill_name, file_name in extra_resources:
        entry = registry.get(skill_name)
        if entry is None:
            notes.append(f"resource 跳过未知 skill: {skill_name}/{file_name}")
            continue
        rpath = entry.resource_path(file_name)
        if rpath is None or not rpath.exists():
            notes.append(
                f"resource 不存在或未声明: skill={skill_name} file={file_name}"
            )
            continue
        try:
            body = rpath.read_text(encoding="utf-8")
        except OSError as e:
            notes.append(f"resource 读取失败 {rpath}: {e}")
            continue
        rtokens = _approx_tokens(body)
        if rtokens > bs.per_skill_cap:
            notes.append(
                f"resource {skill_name}/{file_name} 超 per_skill_cap，跳过"
            )
            continue
        if total_tokens + rtokens > bs.hard_token_cap:
            notes.append(
                f"resource {skill_name}/{file_name} 触碰 hard_token_cap，跳过"
            )
            continue
        parts.append(_render_resource_block(skill_name, file_name, body))
        total_tokens += rtokens

    # Footer with the load-tag instructions for the model. Cheap, always
    # included so agents never forget how to escalate.
    parts.append(_LOAD_TAG_HINT)
    total_tokens += _approx_tokens(_LOAD_TAG_HINT)

    return PromptAssembly(
        text="\n\n".join(p for p in parts if p),
        activated=tuple(activated),
        skipped_for_budget=tuple(skipped),
        listing_skill_count=listing_count,
        estimated_tokens=total_tokens,
        notes=tuple(notes),
    )


# ---------------------------------------------------------------------------
# Block rendering
# ---------------------------------------------------------------------------


_LOAD_TAG_HINT = """\
## 渐进式 skill 加载协议（重要）
- 若你需要某个 skill 的完整内容，请在你的回答中**单独一行**写：
  `<load_skill name="skill-name"/>`，下一轮会自动注入完整正文。
- 若你需要某个 skill 声明的资源文件，请单独一行写：
  `<load_resource skill="skill-name" file="file-name.md"/>`。
- 这两个标签**只用于元控制**，不会破坏你正常的输出格式（例如 ```json/```coq 块依然按原协议给出）。
"""


def _render_skill_block(
    entry: SkillEntry, *, marker: str, act: ActivatedSkill
) -> str:
    head = f"## {marker} Skill: {entry.name}"
    sub = entry.description.strip()
    if entry.when_to_use:
        sub += "\n\n*何时使用:* " + entry.when_to_use.strip()
    triggers_blurb = ""
    if act.matched_triggers:
        names = ", ".join(
            f"{t.type}({t.raw})" for t in act.matched_triggers
        )
        triggers_blurb = f"\n\n*触发原因:* {names}"
    body = entry.body.strip()
    return f"{head}\n\n{sub}{triggers_blurb}\n\n{body}"


def _render_resource_block(skill: str, file: str, body: str) -> str:
    return (
        f"## [资源] {skill}/{file}\n\n"
        f"{body.strip()}"
    )


# ---------------------------------------------------------------------------
# Load directive parsing
# ---------------------------------------------------------------------------


_LOAD_SKILL_RE = re.compile(
    r"<load_skill\s+name\s*=\s*[\"']([^\"']+)[\"']\s*/?>",
    re.I,
)
_LOAD_RESOURCE_RE = re.compile(
    r"<load_resource\s+skill\s*=\s*[\"']([^\"']+)[\"']"
    r"\s+file\s*=\s*[\"']([^\"']+)[\"']\s*/?>",
    re.I,
)


@dataclass
class LoadDirectives:
    """Result of :func:`parse_load_directives`."""

    skills: tuple[str, ...] = ()
    resources: tuple[tuple[str, str], ...] = ()

    def __bool__(self) -> bool:
        return bool(self.skills or self.resources)


def parse_load_directives(text: str) -> LoadDirectives:
    """Extract ``<load_skill>`` / ``<load_resource>`` requests from text.

    Duplicates are de-duplicated while preserving order of first
    appearance, which matters for log output.
    """
    if not text:
        return LoadDirectives()
    seen_s: set[str] = set()
    skills: list[str] = []
    for m in _LOAD_SKILL_RE.finditer(text):
        name = m.group(1).strip()
        if name and name not in seen_s:
            seen_s.add(name)
            skills.append(name)
    seen_r: set[tuple[str, str]] = set()
    resources: list[tuple[str, str]] = []
    for m in _LOAD_RESOURCE_RE.finditer(text):
        skill = m.group(1).strip()
        file = m.group(2).strip()
        key = (skill, file)
        if skill and file and key not in seen_r:
            seen_r.add(key)
            resources.append(key)
    return LoadDirectives(skills=tuple(skills), resources=tuple(resources))


def strip_load_directives(text: str) -> str:
    """Remove any ``<load_skill>`` / ``<load_resource>`` tags from ``text``.

    Useful before downstream parsers (e.g. tactic extraction) so the
    meta-control tags don't leak into the structured output.
    """
    if not text:
        return text
    cleaned = _LOAD_SKILL_RE.sub("", text)
    cleaned = _LOAD_RESOURCE_RE.sub("", cleaned)
    return cleaned
