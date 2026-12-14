"""Heuristic memory-candidate extraction from completed proof ideas."""

from __future__ import annotations

import logging
import re
from pathlib import Path

from memory.store import MemoryStore
from storage.idea_store import ProofIdea, ProofStep

log = logging.getLogger(__name__)


class MemoryExtractor:
    """Creates conservative pending memory candidates.

    The first implementation deliberately writes candidates, not active
    memories. This mirrors Claude Code's anti-pollution principle while still
    making successful runs available for later review and promotion.
    """

    def __init__(
        self,
        store: MemoryStore,
        *,
        enabled: bool = True,
        auto_candidates: bool = True,
        source_roots: list[str | Path] | None = None,
    ) -> None:
        self.store = store
        self.enabled = enabled
        self.auto_candidates = auto_candidates
        self.source_roots = [Path(p) for p in (source_roots or []) if p]

    def extract_after_theorem(
        self,
        *,
        idea: ProofIdea,
        outcome_status: str,
        statement: str,
        manual_path: Path,
    ) -> list[Path]:
        if not self.enabled or not self.auto_candidates:
            return []
        written: list[Path] = []
        try:
            if outcome_status == "completed" and idea.final_proof:
                failure_paths, failure_refs = _extract_failure_candidates(
                    self.store, idea, statement
                )
                written.extend(failure_paths)
                if _is_high_quality_proof_pattern(idea):
                    written.append(
                        self.store.create_candidate(
                            typ="proof_pattern",
                            slug=f"{idea.func}_{idea.theorem}_proof_pattern",
                            title=f"Proof pattern candidate: {idea.theorem}",
                            description=(
                                "Auto-extracted proof roadmap candidate from a completed AdaSHiP run."
                            ),
                            body=_render_proof_pattern_candidate(
                                idea, statement, failure_refs
                            ),
                            metadata={
                                "agents": ["idea-plan", "idea-judge", "prove"],
                                "tags": _core_predicates(statement + "\n" + idea.goal),
                                "related_lemmas": [
                                    f"lemma://{name}"
                                    for name in _lemma_like_names(idea.final_proof)[:12]
                                ],
                                "source_vcs": [idea.theorem],
                                "source_ideas": [str(manual_path)],
                                "source_project": str(_project_root_hint(manual_path)),
                            },
                            confidence=5.0,
                        )
                    )
                for path in _extract_lemma_candidates(
                    self.store, idea, statement, manual_path, self.source_roots
                ):
                    written.append(path)
            else:
                failure_paths, _ = _extract_failure_candidates(
                    self.store, idea, statement
                )
                written.extend(failure_paths)
        except Exception:
            log.debug("memory extraction failed for %s", idea.theorem, exc_info=True)
        return written

    def extract_from_query_result(
        self,
        *,
        theorem: str,
        func: str,
        query: str,
        query_output: str,
        manual_path: Path,
    ) -> list[Path]:
        if not self.enabled or not self.auto_candidates:
            return []
        names = _lemma_names_from_query_output(query_output)
        written: list[Path] = []
        for name in names[:10]:
            decl, proof, source = _find_coq_declaration(
                name, manual_path, self.source_roots
            )
            body = "\n".join(
                [
                    f"# Lemma Knowledge Candidate: {name}",
                    "",
                    "## Lemma statement",
                    "```coq",
                    decl or "(statement unavailable; verify with Check/Search)",
                    "```",
                    "",
                    "## Proof",
                    "```coq",
                    proof or "(proof body not found automatically)",
                    "```",
                    "",
                    "## Source",
                    source or "(source not found)",
                    "",
                    "## 用途",
                    f"该 lemma 由查询 `{query.strip()}` 在 `{theorem}` 证明过程中召回。需要人工审查其用途和适用 goal shape。",
                    "",
                    "## Query result excerpt",
                    "```text",
                    query_output[:4000],
                    "```",
                    "",
                    "## 使用原则",
                    f"使用前必须执行 `Check {name}.` 或依赖当前查询结果确认 statement。",
                ]
            )
            written.append(
                self.store.create_candidate(
                    typ="lemma_knowledge",
                    slug=f"query_lemma_{name}",
                    title=name,
                    description=f"Auto-extracted from query `{query.strip()}` in `{theorem}`.",
                    body=body,
                    metadata={
                        "agents": ["idea-plan", "prove", "idea-judge"],
                        "source_vcs": [theorem],
                        "source_file": str(manual_path),
                        "source_project": str(_project_root_hint(manual_path)),
                        "tags": [name, func],
                    },
                    confidence=4.0,
                )
            )
        return written


def _render_proof_pattern_candidate(
    idea: ProofIdea,
    statement: str,
    failure_refs_by_step: dict[int, list[str]],
) -> str:
    preprocess = _detect_preprocess(idea)
    predicates = _core_predicates(statement + "\n" + idea.goal + "\n" + idea.final_proof)
    lines = [
        f"# Proof Pattern Candidate: {idea.theorem}",
        "",
        "## VC 特征",
        "",
        "该候选来自一次完整证明。VC 名称仅作为来源记录，不应用于相似度主导召回。",
        "",
        "适用来源：",
        f"- source VC: `{idea.theorem}`",
        f"- preprocess: `{preprocess or 'none/unknown'}`",
        "- state observation: raw theorem + observed initial proof state",
        "",
        "关键谓词 / 触发特征：",
        *(f"- `{p}`" for p in predicates),
        "",
        "### Theorem statement",
        "```coq",
        statement.strip() or "(statement unavailable)",
        "```",
    ]
    if idea.goal:
        lines.extend(["", "### Observed initial proof state", "```coq", idea.goal.strip(), "```"])
    lines.extend(
        [
            "",
            "## 证明路线总览",
            "",
            idea.summary or "(summary unavailable)",
            "",
            "该路线应被 idea-agent 当作可复用证明经验，而不是最终 proof script。",
            "",
        ]
    )
    for step in idea.steps:
        refs = list(step.related_failures) + failure_refs_by_step.get(step.index, [])
        lemmas = list(step.related_lemmas)
        lines.extend(
            [
                f"### Step {step.index}: {step.description}",
                "",
                "目标状态特征 / 预期变化：",
                "",
                step.expected_state_change or "(not recorded)",
                "",
                f"- expected tactic: `{step.expected_tactic or 'n/a'}`",
                f"- rationale: {step.rationale or 'n/a'}",
            ]
        )
        if step.key_hints:
            lines.extend(["", "关键提示："])
            lines.extend(f"- {h}" for h in step.key_hints)
        actual_tactic = _clean_coq_text(step.actual_tactic)
        if actual_tactic:
            lines.extend(
                ["", "推荐 tactic sketch / 实际采用：", "```coq", actual_tactic, "```"]
            )
        if lemmas:
            lines.extend(["", "相关 lemma："])
            lines.extend(f"- {ref}" for ref in lemmas)
        if refs:
            lines.extend(["", "相关 failure："])
            lines.extend(f"- {ref}" for ref in refs)
        lines.append("")
    hard_steps = [
        s for s in idea.steps if s.key_hints or failure_refs_by_step.get(s.index)
    ]
    if hard_steps:
        lines.extend(["## 难点提示", ""])
        for step in hard_steps[:6]:
            lines.extend([f"### Step {step.index}", ""])
            if step.key_hints:
                lines.extend(f"- {h}" for h in step.key_hints)
            for ref in failure_refs_by_step.get(step.index, []):
                lines.append(f"- 避免相关失败：{ref}")
            lines.append("")
    lines.extend(["## 最终证明", "", "```coq", _clean_coq_text(idea.final_proof), "```"])
    return "\n".join(lines)


def _extract_failure_candidates(
    store: MemoryStore, idea: ProofIdea, statement: str
) -> tuple[list[Path], dict[int, list[str]]]:
    written: list[Path] = []
    refs_by_step: dict[int, list[str]] = {}
    for step in idea.steps:
        failures = [
            a
            for a in step.attempts
            if str(a.get("error") or "").strip()
            and str(a.get("status") or "") not in {"accepted"}
            and not _is_markup_only_failure(a)
        ]
        if not failures:
            continue
        body = _render_failure_candidate(idea, step.index, statement, failures)
        path = store.create_candidate(
            typ="failure_pattern",
            slug=f"{idea.func}_{idea.theorem}_step{step.index}_failure",
            title=f"Failure pattern candidate: {idea.theorem} step {step.index}",
            description=(
                "Auto-extracted failed tactic/error pattern from AdaSHiP attempts."
            ),
            body=body,
            metadata={
                "agents": ["prove", "idea-judge"],
                "source_vcs": [idea.theorem],
                "related_patterns": [],
                "related_lemmas": step.related_lemmas,
                "error_signatures": _error_signatures(failures),
            },
            confidence=4.0,
        )
        written.append(path)
        item = store.load_path(path)
        if item is not None:
            refs_by_step.setdefault(step.index, []).append(item.id)
    return written, refs_by_step


def _render_failure_candidate(idea: ProofIdea, step_index: int, statement: str, failures: list[dict]) -> str:
    step = next((s for s in idea.steps if s.index == step_index), None)
    lines = [
        f"# Failure Pattern Candidate: {idea.theorem} step {step_index}",
        "",
        "## 对应证明步骤",
        "",
        step.description if step else "(step unavailable)",
        "",
        "## Theorem statement",
        "```coq",
        statement.strip() or "(statement unavailable)",
        "```",
    ]
    if step and step.expected_state_change:
        lines.extend(["", "## 预期状态变化", "", step.expected_state_change])
    for i, attempt in enumerate(failures, 1):
        tactic = _clean_coq_text(str(attempt.get("tactic") or attempt.get("query") or "").strip())
        error = str(attempt.get("error") or "").strip()
        reason = str(attempt.get("judgment_reason") or "").strip()
        before = str(attempt.get("state_before") or "").strip()
        lines.extend(["", f"### Attempt {i}"])
        if before:
            lines.extend(["", "关键证明状态：", "```coq", before, "```"])
        if tactic:
            lines.extend(["", "错误尝试：", "```coq", tactic, "```"])
        if error:
            lines.extend(["", "错误信息：", "```text", error, "```"])
        if reason:
            lines.extend(["", "判断/可能原因：", "", reason])
        else:
            lines.extend(["", "判断/可能原因：", "", _heuristic_failure_reason(error)])
    actual_tactic = _clean_coq_text(step.actual_tactic) if step else ""
    if actual_tactic:
        lines.extend(
            [
                "",
                "## 推荐修复 / 最后正确代码",
                "",
                "优先参考最终被接受的 tactic；使用前仍需对齐当前 proof state。",
                "```coq",
                actual_tactic,
                "```",
            ]
        )
    return "\n".join(lines)


def _extract_lemma_candidates(
    store: MemoryStore,
    idea: ProofIdea,
    statement: str,
    manual_path: Path,
    source_roots: list[Path] | None = None,
) -> list[Path]:
    names = _lemma_like_names(idea.final_proof)
    written: list[Path] = []
    for name in names[:12]:
        written.append(
            store.create_candidate(
                typ="lemma_knowledge",
                slug=f"lemma_{name}",
                title=name,
                description=f"Auto-extracted lemma-use candidate from proof `{idea.theorem}`.",
                body=_render_lemma_candidate(
                    name, idea, statement, manual_path, source_roots
                ),
                metadata={
                    "agents": ["idea-plan", "prove", "idea-judge"],
                    "source_vcs": [idea.theorem],
                    "tags": [name],
                },
                confidence=4.0,
            )
        )
    return written


_DIRTY_MARKERS = ("</think>", "<think", "</analysis>", "<analysis")
_FALLBACK_PLAN_MARKERS = (
    "探索式推进：先 intros",
    "缺乏结构化计划",
    "plan parse failed",
)


def _is_high_quality_proof_pattern(idea: ProofIdea) -> bool:
    """Avoid promoting parser/fallback artifacts into long-lived memory."""
    if not idea.summary.strip():
        return False
    if _has_dirty_markup(idea.final_proof):
        return False
    if len(idea.steps) < 2:
        return False
    for step in idea.steps:
        text = "\n".join(
            [
                step.description,
                step.expected_tactic,
                step.expected_state_change,
                step.rationale,
                step.actual_tactic,
            ]
        )
        if _has_dirty_markup(text):
            return False
        if any(marker in text for marker in _FALLBACK_PLAN_MARKERS):
            return False
    return True


def _is_markup_only_failure(attempt: dict) -> bool:
    tactic = str(attempt.get("tactic") or attempt.get("query") or "")
    error = str(attempt.get("error") or "")
    return _has_dirty_markup(tactic) or (
        "Undefined token" in error and _has_dirty_markup(tactic)
    )


def _has_dirty_markup(text: str) -> bool:
    return any(marker in (text or "") for marker in _DIRTY_MARKERS)


def _clean_coq_text(text: str) -> str:
    if not text:
        return ""
    text = re.sub(r"</?think[^>]*>", "", text, flags=re.I)
    text = re.sub(r"</?(?:analysis|final|commentary)[^>]*>", "", text, flags=re.I)
    return text.strip()


def _render_lemma_candidate(
    name: str,
    idea: ProofIdea,
    statement: str,
    manual_path: Path,
    source_roots: list[Path] | None = None,
) -> str:
    decl, proof, source = _find_coq_declaration(name, manual_path, source_roots)
    return "\n".join(
        [
            f"# Lemma Knowledge Candidate: {name}",
            "",
            "## Lemma statement",
            "",
            "```coq",
            decl or "(statement not found automatically; run `Check " + name + ".`)",
            "```",
            "",
            "## Source",
            "",
            source or "(source not found)",
            "",
            "## Proof",
            "",
            "```coq",
            proof or "(proof body not found automatically)",
            "```",
            "",
            "## 用途",
            "",
            f"该 lemma 在 `{idea.theorem}` 的成功证明中被使用。候选用途需要人工审查，可结合下面的来源 theorem 和使用片段补充适用 goal shape。",
            "",
            "## 什么时候考虑使用",
            "",
            "- 当前 goal / step 中出现与 lemma 名称、statement 或使用片段相同的谓词时。",
            "- 使用前必须先 `Check " + name + ".`，以当前 Coq 环境为准。",
            "",
            "## 参数注意事项",
            "",
            "- 不要猜参数顺序；优先通过 `Check` / `Print` 确认。",
            "- 如果 tactic 报错，应关联或新建 failure_pattern。",
            "",
            "## 来源 theorem",
            "```coq",
            statement.strip() or "(statement unavailable)",
            "```",
            "",
            "## 使用片段",
            "```coq",
            idea.final_proof.strip(),
            "```",
        ]
    )


def _detect_preprocess(idea: ProofIdea) -> str:
    for step in idea.steps:
        text = "\n".join([step.expected_tactic, step.actual_tactic])
        m = re.search(r"\b(pre_process(?:_default)?\s*\.)", text)
        if m:
            return m.group(1)
    m = re.search(r"\b(pre_process(?:_default)?\s*\.)", idea.final_proof)
    return m.group(1) if m else ""


def _core_predicates(text: str) -> list[str]:
    known = [
        "store_char_array",
        "store_char_array_missing_i_rec",
        "store_undef_char_array_rec",
        "store_undef_char_array_missing_i_rec",
        "replace_Znth",
        "str_chr",
        "safeExec",
        "derivable1_trans",
        "sep_apply",
        "entailer",
        "cancel",
    ]
    return [k for k in known if k in text]


def _heuristic_failure_reason(error: str) -> str:
    lower = error.lower()
    if "cannot find witness" in lower:
        return "可能是 lemma 前件与当前空间资源形态/顺序不匹配，或参数实例化不足。"
    if "not found" in lower or "reference" in lower:
        return "可能引用了当前环境中不存在的名字；应先使用 `Search`/`Check` 确认。"
    if "no such goal" in lower:
        return "可能 tactic 已经关闭目标后又继续执行，或 proof script 尾部重复。"
    if "unable to unify" in lower:
        return "可能 lemma 方向、参数或目标形态不匹配。"
    return "需要结合当前 proof state 判断；不要原样重复该失败 tactic。"


def _error_signatures(failures: list[dict]) -> list[str]:
    sigs: list[str] = []
    for item in failures:
        err = str(item.get("error") or "").strip()
        if not err:
            continue
        first = err.splitlines()[0][:120]
        if first and first not in sigs:
            sigs.append(first)
    return sigs[:8]


def _lemma_like_names(proof: str) -> list[str]:
    names: list[str] = []
    for line in proof.splitlines():
        stripped = line.strip()
        if not stripped or stripped.startswith(("(*", "#")):
            continue
        if not re.match(r"^(apply|eapply|rewrite|sep_apply|prop_apply)\b", stripped):
            continue
        tokens = stripped.replace("(", " ").replace(")", " ").replace(";", " ").split()
        for i, token in enumerate(tokens):
            token = token.strip(".,[]{}")
            if token in {"apply", "eapply", "rewrite", "sep_apply", "prop_apply", "<-"}:
                continue
            if i > 2:
                break
            if "_" in token and token[0].isalpha() and token not in names:
                names.append(token)
    return names


def _lemma_names_from_query_output(text: str) -> list[str]:
    names: list[str] = []
    for m in re.finditer(r"`([A-Za-z_][A-Za-z0-9_']*)`", text):
        name = m.group(1)
        if name not in names:
            names.append(name)
    for m in re.finditer(
        r"\b(?:Lemma|Theorem|Corollary|Fact|Remark)\s+([A-Za-z_][A-Za-z0-9_']*)",
        text,
    ):
        name = m.group(1)
        if name not in names:
            names.append(name)
    return [n for n in names if "_" in n][:30]


_COQ_DECL_RE = re.compile(
    r"^\s*(Lemma|Theorem|Corollary|Proposition|Fact|Remark|Definition)\s+"
    r"([A-Za-z_][A-Za-z0-9_']*)\b"
)
_COQ_DECL_STOP_RE = re.compile(r"^\s*(Proof|Qed|Defined|Admitted|Next\s+Obligation)\b")


def _find_coq_declaration(
    name: str, manual_path: Path, source_roots: list[Path] | None = None
) -> tuple[str, str, str]:
    roots = [
        manual_path.parent,
        manual_path.parents[2] if len(manual_path.parents) > 2 else manual_path.parent,
        *(source_roots or []),
    ]
    seen: set[Path] = set()
    for root in roots:
        if not root.exists():
            continue
        files = sorted(root.rglob("*.v")) if root.is_dir() else [root]
        for path in files:
            try:
                resolved = path.resolve()
            except OSError:
                continue
            if resolved in seen:
                continue
            seen.add(resolved)
            try:
                text = path.read_text(encoding="utf-8", errors="replace")
            except OSError:
                continue
            decl = _extract_declaration(text, name)
            if decl:
                proof = _extract_proof_body(text, name)
                return decl, proof, str(path)
    return "", "", ""


def _extract_declaration(text: str, name: str) -> str:
    lines = text.splitlines()
    i = 0
    while i < len(lines):
        m = _COQ_DECL_RE.match(lines[i])
        if not m or m.group(2) != name:
            i += 1
            continue
        chunk = [lines[i].strip()]
        i += 1
        while i < len(lines):
            cur = lines[i]
            if _COQ_DECL_STOP_RE.match(cur) or _COQ_DECL_RE.match(cur):
                break
            stripped = cur.strip()
            if stripped:
                chunk.append(stripped)
            if stripped.endswith("."):
                break
            if len(chunk) >= 60:
                break
            i += 1
        return "\n".join(chunk)
    return ""


def _project_root_hint(path: Path) -> Path:
    """Best-effort verification project root for cross-project provenance."""
    parts = path.parts
    if "VC" in parts:
        idx = parts.index("VC")
        if idx > 0:
            return Path(*parts[:idx])
    return path.parent


def _extract_proof_body(text: str, name: str) -> str:
    m = None
    for candidate in _COQ_DECL_RE.finditer(text):
        if candidate.group(2) == name:
            m = candidate
            break
    if m is None:
        return ""
    next_decl = _COQ_DECL_RE.search(text, m.end())
    end = next_decl.start() if next_decl else len(text)
    block = text[m.start() : end]
    proof_start = re.search(r"\bProof\s*\.", block)
    if not proof_start:
        return ""
    proof_end = re.search(r"\b(Qed|Defined|Admitted)\s*\.", block[proof_start.end() :])
    if not proof_end:
        return block[proof_start.start() :].strip()
    abs_end = proof_start.end() + proof_end.end()
    return block[proof_start.start() : abs_end].strip()

