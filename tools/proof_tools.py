"""
Proof-specific tools + Phase-3 context builders.

The tools in this module are what distinguish a Phase-3 agent from a
generic Coq helper: they know about the project layout, the per-function
``*_proof_manual.v`` convention, and the VC-kind taxonomy (entail / return
/ which_implies / safety / pure).
"""
from __future__ import annotations

import re
from pathlib import Path
from typing import Any

from pipeline.compiler import VerifyPipeline


# ---------------------------------------------------------------------------
# `list_admitted` — return the names of Admitted lemmas still remaining in
# <func>_proof_manual.v. Drop-in local replacement for qcp-mcp's list_admitted.
# ---------------------------------------------------------------------------

_LEMMA_HEADER_RE = re.compile(
    r"^\s*(?:Theorem|Lemma|Proposition|Corollary|Fact|Example|Remark)\s+"
    r"([A-Za-z_][A-Za-z0-9_']*)",
    re.MULTILINE,
)
_ADMITTED_RE = re.compile(r"^\s*Admitted\.", re.MULTILINE)


def list_admitted(pipeline: VerifyPipeline, args: dict) -> str:
    func_name = args.get("func_name") or args.get("function_name")
    if not func_name:
        return "Error: list_admitted requires 'func_name'"
    manual = pipeline.project.vc_dir / f"{func_name}_proof_manual.v"
    if not manual.exists():
        return f"Error: {manual} not found"

    text = manual.read_text(errors="replace")
    headers = [(m.group(1), m.start()) for m in _LEMMA_HEADER_RE.finditer(text)]
    admit_positions = [m.start() for m in _ADMITTED_RE.finditer(text)]
    if not admit_positions:
        return f"OK: no Admitted lemmas in {manual.name} (total lemmas: {len(headers)})"

    admitted: list[str] = []
    for adm_pos in admit_positions:
        best: tuple[str, int] | None = None
        for name, pos in headers:
            if pos < adm_pos and (best is None or pos > best[1]):
                best = (name, pos)
        if best is not None:
            admitted.append(best[0])
    lines = [f"Admitted lemmas in {manual.name} ({len(admitted)}/{len(headers)}):"]
    lines += [f"  - {n}" for n in admitted]
    return "\n".join(lines)


# ---------------------------------------------------------------------------
# `search_lib_lemmas` — cheap keyword grep over project-local lib/*.v sigs.
# ---------------------------------------------------------------------------

_LIB_SIG_RE = re.compile(
    r"^(?:Lemma|Theorem|Definition|Fixpoint)\s+(\S+?)\s*[:(].*?(?:\n.*?)*?\.\s*$",
    re.MULTILINE,
)


def search_lib_lemmas(pipeline: VerifyPipeline, args: dict) -> str:
    kw = (args.get("keyword") or args.get("query") or "").strip().lower()
    only_file = args.get("file")
    limit = int(args.get("limit", 40))
    lib_dir = pipeline.project.lib_dir
    if not lib_dir.exists():
        return f"Error: lib_dir {lib_dir} does not exist"

    files: list[Path]
    if only_file:
        p = lib_dir / only_file
        if not p.suffix:
            p = p.with_suffix(".v")
        if not p.exists():
            return f"Error: lib file not found: {p}"
        files = [p]
    else:
        files = sorted(lib_dir.glob("*.v"))

    out: list[str] = []
    total = 0
    for vf in files:
        try:
            text = vf.read_text(errors="replace")
        except OSError as exc:
            out.append(f"# {vf.name}: read error {exc}")
            continue
        hits: list[str] = []
        for m in _LIB_SIG_RE.finditer(text):
            sig = m.group(0).replace("\n", " ").strip()
            if kw and kw not in sig.lower():
                continue
            if len(sig) > 200:
                sig = sig[:200] + " ..."
            hits.append(f"  - {sig}")
            total += 1
            if total >= limit:
                break
        if hits:
            out.append(f"### lib/{vf.name} ({len(hits)} match)")
            out.extend(hits)
        if total >= limit:
            out.append(f"\n... result capped at limit={limit} (raise via 'limit')")
            break
    if not out:
        return (f"No matches for keyword={kw!r}"
                + (f" in {only_file}" if only_file else "")
                + f" under {lib_dir}.")
    return "\n".join(out)


# ---------------------------------------------------------------------------
# Phase-3 context builders — identical to verify-agent's versions but
# exposed here so the ProverAgent and the CLI can both reuse them.
# ---------------------------------------------------------------------------

# Match any ``Lemma/Theorem <full_name> ...`` block that is ultimately closed
# by ``Admitted.``.  Covers every statement shape found in QCP-style projects:
#
#   * ``Lemma proof_of_<fname>_<kind>_wit_<n> : <fname>_<kind>_wit_<n>.``
#     followed by ``Proof.\n...Admitted.``  (VC witness lemmas — the statement
#     is a single identifier defined in ``*_goal.v``)
#   * ``Lemma <strategy>_correctness : <strategy>.``
#     followed by one or more tactic lines and ``Admitted.``
#   * full-proposition helper lemmas, including the ``Theorem`` keyword and
#     binders before the colon, e.g.
#     ``Theorem cons_eq : forall [A : Type] ... .``  or
#     ``Lemma free_exclude_i_split (sg: StableGlobVars) ... : ... .``
#
# The tempered middle part refuses to cross the next top-level declaration,
# so a ``Qed.``-closed block never swallows a later ``Admitted.``.
#
# Group 1: full lemma name (used by rocq-mcp / text rewriting).
# Group 2: statement + proof body between the name and ``Admitted.`` (used to
#          recover the goal-file short name when the statement is a single
#          identifier).
_ADMITTED_LEMMA_RE = re.compile(
    r"(?m)^[ \t]*(?:Lemma|Theorem)\s+([A-Za-z_][A-Za-z0-9_']*)"
    r"((?:(?!^[ \t]*(?:Lemma|Theorem|Definition|Fixpoint)\b).)*?)"
    r"^[ \t]*Admitted\s*\.",
    re.DOTALL,
)

# ``: <single_identifier>.`` statement — the RHS names the goal/def in
# ``*_goal.v`` (VC witness naming scheme).
_SHORT_STMT_RE = re.compile(
    r"\A\s*:\s*([A-Za-z_][A-Za-z0-9_']*)\s*\.\s*(?:\n|\Z)"
)


def extract_admitted_targets(manual_text: str) -> list[tuple[str, str]]:
    """Return ``(full_name, short_name)`` pairs for every ``Admitted.`` lemma.

    For VC witness lemmas (``Lemma proof_of_X : X.``) the short name is the
    goal-file identifier ``X``.  For full-proposition helper lemmas/theorems
    there is no goal-file counterpart, so the short name falls back to the
    full name itself.
    """
    if not manual_text:
        return []
    seen: set[str] = set()
    out: list[tuple[str, str]] = []
    for m in _ADMITTED_LEMMA_RE.finditer(manual_text):
        full, middle = m.group(1), m.group(2)
        if full in seen:
            continue
        seen.add(full)
        short_m = _SHORT_STMT_RE.match(middle)
        out.append((full, short_m.group(1) if short_m else full))
    return out


def extract_admitted_lemma_names(manual_text: str) -> list[str]:
    """Return the full ``Lemma`` names that are still ``Admitted.``.

    The full name is what ``rocq-mcp`` needs for ``rocq_start(theorem=...)``
    and what text-level rewriting looks for.
    """
    return [full for full, _ in extract_admitted_targets(manual_text)]


def strip_proof_of(name: str) -> str:
    """Return the ``goal.v`` side short name, stripping the ``proof_of_``
    prefix if present.  This is a best-effort fallback; when both names are
    needed together prefer :func:`extract_admitted_targets`.
    """
    if name.startswith("proof_of_"):
        return name[len("proof_of_"):]
    return name


_DEFINITION_RE = re.compile(
    r"^Definition\s+(\S+?)\s*:=\s*([\s\S]*?)\n\.\s*\n",
    re.MULTILINE,
)


def extract_lemma_definitions(goal_text: str, lemma_names: list[str]) -> str:
    if not goal_text or not lemma_names:
        return ""
    found: dict[str, str] = {}
    for m in _DEFINITION_RE.finditer(goal_text):
        name = m.group(1)
        if name in lemma_names and name not in found:
            body = m.group(2).rstrip()
            if len(body) > 2000:
                body = body[:2000] + "\n  (* ... truncated ... *)"
            found[name] = body
    if not found:
        return ""
    parts: list[str] = []
    for name in lemma_names:
        if name in found:
            parts.append(f"### `{name}`\n```coq\nDefinition {name} :=\n{found[name]}\n.\n```")
    return "\n\n".join(parts)


def build_lib_lemma_index(lib_dir: Path) -> str:
    if not lib_dir.exists():
        return ""
    lines: list[str] = []
    for vf in sorted(lib_dir.glob("*.v")):
        try:
            text = vf.read_text(errors="replace")
        except OSError:
            continue
        names: list[str] = []
        for m in _LIB_SIG_RE.finditer(text):
            sig = m.group(0).replace("\n", " ").strip()
            if len(sig) > 200:
                sig = sig[:200] + " ..."
            names.append(sig)
        if names:
            lines.append(f"### `lib/{vf.name}` ({len(names)} entries)")
            for s in names[:80]:
                lines.append(f"  - {s}")
            if len(names) > 80:
                lines.append(f"  ... and {len(names) - 80} more")
    return "\n".join(lines)


TOOL_SCHEMAS: dict[str, dict[str, Any]] = {
    "list_admitted": {
        "description": "List the Admitted lemma names remaining in <func>_proof_manual.v.",
        "input_schema": {
            "type": "object",
            "properties": {"func_name": {"type": "string"}},
            "required": ["func_name"],
        },
    },
    "search_lib_lemmas": {
        "description": "Keyword-grep over `lib/*.v` Lemma/Theorem/Definition signatures.",
        "input_schema": {
            "type": "object",
            "properties": {
                "keyword": {"type": "string"},
                "file": {"type": "string"},
                "limit": {"type": "integer"},
            },
        },
    },
}
