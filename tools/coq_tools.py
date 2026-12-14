"""
Coq / Rocq tools — local implementations of what verify-agent's rocq-mcp
exposed as an MCP service. These are plain functions the agent dispatches
via ``TOOL_FUNCTIONS`` instead of spawning an MCP subprocess, so the
AdaSHiP stays self-contained.

Provides:
  - ``rocq_compile``    compile a full .v source string with project loadpath
  - ``rocq_verify``     compile + Print Assumptions; classifies suspicious axioms
  - ``rocq_auto_solve`` try a menu of standard tactics on the last theorem
  - ``rocq_query``      run Search / Check / Print / About
  - ``compile_coq``     compile a project-relative .v file (wraps the pipeline)
"""
from __future__ import annotations

import logging
import re
import shlex
import time
from pathlib import Path
from typing import Any

from pipeline.compiler import VerifyPipeline, CompileResult

log = logging.getLogger(__name__)


_MAX_ERROR_LENGTH = 4000
_COQC_DIAG_RE = re.compile(
    r'(File "([^"]*)", line (\d+), characters (\d+)-(\d+):\s*\n)(.*?)(?=File "|$)',
    re.DOTALL,
)
_KIND_RE = re.compile(r"^(Error|Warning)\b")
_TMP_PATH_RE = re.compile(r'"[^"]*\.v"')


def _format_error(stderr: str, source: str) -> str:
    """Reformat coqc stderr into LLM-friendly feedback with source annotations."""
    if not stderr:
        return ""
    source_lines = source.splitlines()
    diagnostics = list(_COQC_DIAG_RE.finditer(stderr))
    if not diagnostics:
        cleaned = _TMP_PATH_RE.sub('"<proof>"', stderr).strip()
        return cleaned[-_MAX_ERROR_LENGTH:]

    parts: list[str] = []
    for m in diagnostics:
        body = m.group(6).strip()
        kind_m = _KIND_RE.match(body)
        kind = kind_m.group(1) if kind_m else "Error"
        line = int(m.group(3))
        char_start = int(m.group(4))
        char_end = int(m.group(5))

        header = f"<proof>, line {line}, characters {char_start}-{char_end}:"
        annotation = ""
        if 0 < line <= len(source_lines):
            src_line = source_lines[line - 1]
            prefix = f"  {line:4d} | "
            caret_offset = len(prefix) + char_start
            caret_len = max(1, char_end - char_start)
            annotation = f"\n{prefix}{src_line}\n{' ' * caret_offset}{'^' * caret_len}"
        parts.append(f"{header}{annotation}\n{body}")
        if kind == "Error":
            break
    return "\n\n".join(parts)[-_MAX_ERROR_LENGTH:]


_FORBIDDEN_PATTERNS = [
    re.compile(r"\bDrop\b", re.IGNORECASE),
    re.compile(r"\bQuit\b", re.IGNORECASE),
    re.compile(r"\bExtraction\b", re.IGNORECASE),
    re.compile(r"\bDeclare\s+ML\s+Module\b", re.IGNORECASE),
]


def _check_forbidden(source: str) -> str | None:
    for pat in _FORBIDDEN_PATTERNS:
        m = pat.search(source)
        if m:
            return f"Forbidden command detected: {m.group(0)!r}"
    return None


# ---------------------------------------------------------------------------
# Tool implementations – each one takes (pipeline, args_dict) and returns str
# ---------------------------------------------------------------------------

def rocq_compile(pipeline: VerifyPipeline, args: dict) -> str:
    """Compile a complete Coq source string with the project's loadpath."""
    source = args.get("source", "")
    if not source:
        return "Error: rocq_compile requires 'source'"
    timeout = int(args.get("timeout", 0) or 0) or None
    extra_raw = args.get("extra_flags", "") or ""
    forbidden = _check_forbidden(source)
    if forbidden:
        return f"Error: {forbidden}"

    try:
        extras = shlex.split(extra_raw) if extra_raw.strip() else []
    except ValueError:
        extras = extra_raw.split()

    r = pipeline.compile_coq_source(source, extra_flags=extras, timeout=timeout)
    if r.success:
        return f"OK ({r.elapsed_sec}s)\n{r.stdout[-2000:]}"
    err = _format_error(r.stderr, source) or r.stderr[-2000:]
    return f"FAIL ({r.elapsed_sec}s)\n{err}"


_STANDARD_AXIOM_PREFIXES = (
    "Coq.Logic.ClassicalFacts.classic",
    "Coq.Logic.Classical_Prop.classic",
    "Coq.Logic.Classical.classic",
    "Coq.Logic.FunctionalExtensionality",
    "Coq.Logic.PropExtensionality",
    "Coq.Logic.ProofIrrelevance",
    "Coq.Logic.ChoiceFacts",
    "Coq.Logic.Eqdep",
    "Coq.Logic.EqdepFacts",
    "Coq.Logic.ClassicalDescription",
    "Coq.Reals.",
)

_SECTION_PAT = re.compile(
    r"^\s*(Axioms|Assumptions|Section Variables|Variables|Parameters|Opaque constants)\s*:\s*$",
    re.MULTILINE | re.IGNORECASE,
)
_CLOSED_PAT = re.compile(
    r"Closed under the global context|does not depend on any assumptions",
    re.IGNORECASE,
)
_ASSUMPTION_LINE = re.compile(
    r"^\s*([A-Za-z_][A-Za-z0-9_.']*)\s*:\s*\S",
    re.MULTILINE,
)
_HEADER_NAMES = {"axioms", "assumptions", "variables", "parameters",
                 "section", "opaque", "constants"}


def _is_standard(name: str) -> bool:
    return any(name == p or name.startswith(p + ".") or name.startswith(p)
               for p in _STANDARD_AXIOM_PREFIXES)


def _classify_assumptions(printed: str) -> dict[str, Any]:
    text = printed or ""
    if not text.strip():
        return {"verdict": "closed", "suspicious": [], "standard": []}

    standard: list[str] = []
    suspicious: list[str] = []

    section_starts = [(m.start(), m.end(), m.group(1).lower())
                      for m in _SECTION_PAT.finditer(text)]
    if not section_starts:
        if _CLOSED_PAT.search(text):
            return {"verdict": "closed", "suspicious": [], "standard": []}
        return {"verdict": "suspicious", "suspicious": ["<unparsed>"], "standard": []}

    for i, (_s, end, kind) in enumerate(section_starts):
        block_end = (section_starts[i + 1][0]
                     if i + 1 < len(section_starts) else len(text))
        block = text[end:block_end]
        for m in _ASSUMPTION_LINE.finditer(block):
            name = m.group(1)
            if name.lower() in _HEADER_NAMES:
                continue
            if kind == "opaque constants":
                continue
            if kind in {"section variables", "variables", "parameters"}:
                suspicious.append(name)
                continue
            if _is_standard(name):
                standard.append(name)
            else:
                suspicious.append(name)

    if suspicious:
        return {"verdict": "suspicious", "suspicious": suspicious, "standard": standard}
    if standard:
        return {"verdict": "standard_only", "suspicious": [], "standard": standard}
    return {"verdict": "closed", "suspicious": [], "standard": []}


_THEOREM_KW_RE = re.compile(
    r"^\s*(Theorem|Lemma|Proposition|Corollary|Fact|Example|Remark)\s+"
    r"([A-Za-z_][A-Za-z0-9_']*)",
    re.MULTILINE,
)
_ADMITTED_RE = re.compile(r"^\s*Admitted\.", re.MULTILINE)


def _find_all_theorems(source: str) -> list[str]:
    return [m.group(2) for m in _THEOREM_KW_RE.finditer(source)]


def rocq_verify(pipeline: VerifyPipeline, args: dict) -> str:
    """Compile and verify the source closes every theorem without suspicious axioms."""
    source = args.get("source", "")
    if not source:
        return "Error: rocq_verify requires 'source'"
    theorem_name = (args.get("theorem_name") or "").strip()
    timeout = int(args.get("timeout", 0) or 0) or None

    forbidden = _check_forbidden(source)
    if forbidden:
        return f"Error: {forbidden}"

    if _ADMITTED_RE.search(source):
        n = len(_ADMITTED_RE.findall(source))
        return (f"FAIL verdict=suspicious\n"
                f"source still contains {n} `Admitted.` occurrence(s)")

    names = [theorem_name] if theorem_name else _find_all_theorems(source)
    names = [n for n in names if n]
    if not names:
        return "Error: no Theorem/Lemma declarations found"

    augmented = source.rstrip() + "\n\n" + "\n".join(
        f"Print Assumptions {n}." for n in names
    ) + "\n"

    r = pipeline.compile_coq_source(augmented, timeout=timeout)
    if not r.success:
        return f"FAIL verdict=compile_error\n{_format_error(r.stderr, source)}"

    cls = _classify_assumptions(r.stdout)
    verdict = cls["verdict"]
    verified = verdict in {"closed", "standard_only"}
    out = [f"{'OK' if verified else 'FAIL'} verdict={verdict}"]
    out.append(f"theorems: {names}")
    if cls["suspicious"]:
        out.append(f"suspicious: {cls['suspicious']}")
    if cls["standard"]:
        out.append(f"standard: {cls['standard']}")
    return "\n".join(out)


# ---------------------------------------------------------------------------
# rocq_auto_solve
# ---------------------------------------------------------------------------

_AUTO_SOLVE_TACTICS: list[str] = [
    "trivial", "reflexivity", "assumption", "exact I",
    "auto", "eauto", "tauto", "intuition",
    "lia", "lra", "nia", "nra",
    "ring", "field", "firstorder",
]
_AUTO_IMPORTS = "From Coq Require Import Lia Lra Ring Field.\n"


def _find_sentence_end(text: str) -> int | None:
    in_comment = 0
    in_str = False
    i = 0
    while i < len(text):
        ch = text[i]
        if in_str:
            if ch == '"':
                in_str = False
            i += 1
            continue
        if in_comment:
            if ch == "*" and i + 1 < len(text) and text[i + 1] == ")":
                in_comment -= 1
                i += 2
                continue
            if ch == "(" and i + 1 < len(text) and text[i + 1] == "*":
                in_comment += 1
                i += 2
                continue
            i += 1
            continue
        if ch == "(" and i + 1 < len(text) and text[i + 1] == "*":
            in_comment = 1
            i += 2
            continue
        if ch == '"':
            in_str = True
            i += 1
            continue
        if ch == ".":
            if i + 1 >= len(text) or text[i + 1] in " \t\n\r":
                return i
        i += 1
    return None


def _parse_last_theorem(source: str) -> tuple[str, str, str, str] | None:
    matches = list(_THEOREM_KW_RE.finditer(source))
    if not matches:
        return None
    m = matches[-1]
    preamble = source[: m.start()]
    rest = source[m.start():]
    dot = _find_sentence_end(rest)
    if dot is None:
        return None
    full = rest[: dot + 1]
    header = re.match(
        r"(Theorem|Lemma|Proposition|Corollary|Fact|Example|Remark)\s+"
        r"([A-Za-z_][A-Za-z0-9_']*)",
        full,
    )
    if not header:
        return None
    return preamble, header.group(1), header.group(2), full


def _build_auto_source(preamble: str, statement: str,
                       pre_tactics: str, tactics: list[str]) -> str:
    parts = [preamble.rstrip(), "", _AUTO_IMPORTS.rstrip(), "", statement, "Proof."]
    if pre_tactics:
        parts.append(f"  intros. {pre_tactics}")
    else:
        parts.append("  intros.")
    alternatives = " | ".join(f"solve [{t}]" for t in tactics)
    parts.append(f"  first [ {alternatives} ].")
    parts.append("Qed.")
    return "\n".join(parts) + "\n"


def _build_single_source(preamble: str, statement: str,
                         pre_tactics: str, tactic: str) -> str:
    parts = [preamble.rstrip(), "", _AUTO_IMPORTS.rstrip(), "", statement, "Proof."]
    if pre_tactics:
        parts.append(f"  intros. {pre_tactics}")
    else:
        parts.append("  intros.")
    parts.append(f"  {tactic}.")
    parts.append("Qed.")
    return "\n".join(parts) + "\n"


def rocq_auto_solve(pipeline: VerifyPipeline, args: dict) -> str:
    """Try standard automation tactics on the last theorem in the problem source."""
    problem = args.get("problem", "")
    if not problem:
        return "Error: rocq_auto_solve requires 'problem'"
    pre_tactics = (args.get("preamble_tactics") or "").strip()
    timeout = int(args.get("timeout", 0) or 0) or pipeline.timeout

    forbidden = _check_forbidden(problem) or (
        _check_forbidden(pre_tactics) if pre_tactics else None
    )
    if forbidden:
        return f"Error: {forbidden}"

    parsed = _parse_last_theorem(problem)
    if parsed is None:
        return "Error: no theorem declaration found in 'problem'"
    preamble, _kw, name, statement = parsed

    pt = pre_tactics
    if pt and not pt.endswith("."):
        pt += "."

    start = time.monotonic()
    combined = _build_auto_source(preamble, statement, pt, _AUTO_SOLVE_TACTICS)
    r = pipeline.compile_coq_source(combined, timeout=timeout)
    if not r.success:
        return (f"FAIL no standard tactic closes the goal\n"
                f"{_format_error(r.stderr, combined)}")

    per_tactic_timeout = max(timeout // 3, 10)
    for tactic in _AUTO_SOLVE_TACTICS:
        if time.monotonic() - start > timeout:
            break
        single = _build_single_source(preamble, statement, pt, tactic)
        sr = pipeline.compile_coq_source(single, timeout=per_tactic_timeout)
        if sr.success:
            proof_lines = ["Proof."]
            proof_lines.append(f"  intros. {pt}" if pt else "  intros.")
            proof_lines.append(f"  {tactic}.")
            proof_lines.append("Qed.")
            return (f"SOLVED theorem={name} tactic={tactic}\n"
                    + "\n".join(proof_lines))

    alternatives = " | ".join(f"solve [{t}]" for t in _AUTO_SOLVE_TACTICS)
    proof_lines = ["Proof."]
    proof_lines.append(f"  intros. {pt}" if pt else "  intros.")
    proof_lines.append(f"  first [ {alternatives} ].")
    proof_lines.append("Qed.")
    return (f"SOLVED theorem={name} tactic=first[...]\n"
            + "\n".join(proof_lines))


# ---------------------------------------------------------------------------
# rocq_query
# ---------------------------------------------------------------------------

_MAX_QUERY_OUTPUT = 8000


def rocq_query(pipeline: VerifyPipeline, args: dict) -> str:
    """Run Search / Check / Print / About in the project loadpath."""
    command = args.get("command", "")
    preamble = args.get("preamble", "") or ""
    timeout = int(args.get("timeout", 0) or 0) or None

    if not command.strip():
        return "Error: rocq_query requires 'command'"
    forbidden = _check_forbidden(command) or _check_forbidden(preamble)
    if forbidden:
        return f"Error: {forbidden}"

    cmd = command.strip()
    if not cmd.endswith("."):
        cmd += "."

    source = (
        f"{preamble.strip()}\n"
        f"Set Printing Width 120.\n"
        f"{cmd}\n"
        "Lemma _prover_agent_dummy : True. Proof. exact I. Qed.\n"
    )
    r = pipeline.compile_coq_source(source, timeout=timeout)
    if not r.success:
        return f"FAIL\n{_format_error(r.stderr, source)}"
    out = r.stdout or "(no output)"
    if len(out) > _MAX_QUERY_OUTPUT:
        out = out[:_MAX_QUERY_OUTPUT] + f"\n... (truncated, {len(out)} total)"
    return f"OK\n{out}"


# ---------------------------------------------------------------------------
# compile_coq — thin wrapper over VerifyPipeline.compile_coq_file
# ---------------------------------------------------------------------------

def compile_coq(pipeline: VerifyPipeline, args: dict) -> str:
    v = args.get("v_file", "") or args.get("path", "")
    if not v:
        return "Error: compile_coq requires 'v_file'"
    p = Path(v)
    if not p.is_absolute():
        candidate = pipeline.project.verify_root / p
        if candidate.exists():
            p = candidate
    if not p.exists():
        return f"Error: file not found: {p}"
    r = pipeline.compile_coq_file(str(p))
    if r.success:
        return f"Compiled OK ({r.elapsed_sec}s): {p}"
    err = _format_error(r.stderr, p.read_text(errors='replace') if p.exists() else "")
    return f"FAIL on {p}\n{err or r.stderr[-2000:]}"


def cleanup_temp(pipeline: VerifyPipeline, args: dict) -> str:
    removed = pipeline.cleanup_temp_files()
    return f"Removed {len(removed)} temp files"


# ---------------------------------------------------------------------------
# Tool specs (for native Claude tool-calling payloads)
# ---------------------------------------------------------------------------

TOOL_SCHEMAS: dict[str, dict] = {
    "rocq_compile": {
        "description": "Compile a complete Coq source string with project loadpath; returns OK / structured error.",
        "input_schema": {
            "type": "object",
            "properties": {
                "source": {"type": "string"},
                "timeout": {"type": "integer"},
                "extra_flags": {"type": "string"},
            },
            "required": ["source"],
        },
    },
    "rocq_verify": {
        "description": "Compile + Print Assumptions; verdict closed/standard_only/suspicious/compile_error.",
        "input_schema": {
            "type": "object",
            "properties": {
                "source": {"type": "string"},
                "theorem_name": {"type": "string"},
            },
            "required": ["source"],
        },
    },
    "rocq_auto_solve": {
        "description": "Try standard automation tactics on the LAST theorem in `problem`.",
        "input_schema": {
            "type": "object",
            "properties": {
                "problem": {"type": "string"},
                "preamble_tactics": {"type": "string"},
            },
            "required": ["problem"],
        },
    },
    "rocq_query": {
        "description": "Run a Coq Search/Check/Print/About command in the project loadpath.",
        "input_schema": {
            "type": "object",
            "properties": {
                "command": {"type": "string"},
                "preamble": {"type": "string"},
            },
            "required": ["command"],
        },
    },
    "compile_coq": {
        "description": "Run coqc on a project-relative .v file with the full loadpath.",
        "input_schema": {
            "type": "object",
            "properties": {"v_file": {"type": "string"}},
            "required": ["v_file"],
        },
    },
    "cleanup_temp": {
        "description": "Remove .vo/.glob/.aux artifacts from the project tree.",
        "input_schema": {"type": "object", "properties": {}},
    },
}
