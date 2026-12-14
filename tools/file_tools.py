"""
File-system tools for AdaSHiP.

No LangChain dependency – the dispatcher just calls these as plain
``fn(args: dict) -> str`` functions. Matches verify-agent's convention
(e.g. path/content/start_line/end_line param names, max_chars cap).
"""
from __future__ import annotations

import os
from pathlib import Path
from typing import Any


def read_file(args: dict) -> str:
    """Read a file with optional 1-based inclusive line range.

    Accepted args:
      path        (required): absolute or workspace-relative path
      start_line  (optional): 1-based inclusive start line
      end_line    (optional): 1-based inclusive end line
      max_chars   (optional): cap returned body (default 30000)
    """
    p_str = args.get("path", "")
    if not p_str:
        return "Error: read_file requires 'path'"
    p = Path(p_str)
    if not p.exists():
        return f"Error: file not found: {p}"

    try:
        text = p.read_text(errors="replace")
    except OSError as e:
        return f"Error reading {p}: {e}"

    lines = text.splitlines(keepends=True)
    total = len(lines)
    max_chars = int(args.get("max_chars", 30000))

    start = args.get("start_line")
    end = args.get("end_line")
    if start is not None or end is not None:
        try:
            s = max(1, int(start)) if start is not None else 1
            e = min(total, int(end)) if end is not None else total
        except (TypeError, ValueError):
            return "Error: start_line/end_line must be integers"
        if s > total:
            return f"[{p}] total {total} lines; start_line {s} is past EOF"
        body = "".join(lines[s - 1:e])
        header = f"[{p}] lines {s}-{min(e, total)} of {total}\n"
        if len(body) > max_chars:
            body = body[:max_chars] + f"\n... (truncated after {max_chars} chars)"
        return header + body

    if len(text) <= max_chars:
        return f"[{p}] {total} lines, {len(text)} chars\n{text}"
    head = text[:max_chars]
    head_lines = head.count("\n")
    return (f"[{p}] {total} lines, {len(text)} chars "
            f"(TRUNCATED: showing first {head_lines} lines / "
            f"{max_chars} chars; re-call with start_line/end_line to page)\n"
            + head)


def write_file(args: dict) -> str:
    p_str = args.get("path", "")
    content = args.get("content", "")
    if not p_str:
        return "Error: write_file requires 'path'"
    p = Path(p_str)
    try:
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(content)
    except OSError as e:
        return f"Error writing {p}: {e}"
    return f"Written {len(content)} bytes to {p}"


def list_dir(args: dict) -> str:
    p = Path(args.get("path", "."))
    if not p.exists():
        return f"Error: directory not found: {p}"
    entries = sorted(p.iterdir())
    return "\n".join(
        f"{'[D]' if e.is_dir() else '[F]'} {e.name}" for e in entries
    )


def read_coq_lib(pipeline_project, args: dict) -> str:
    """Look up a lib/*.v file by fully-qualified module name or bare stem."""
    name = args.get("name", "") or args.get("symbol", "")
    if not name:
        return "Error: read_coq_lib requires 'name'"
    seg = name.rsplit(".", 1)[-1].split("/")[-1]
    lib_dir = pipeline_project.lib_dir
    p = lib_dir / seg
    if not p.suffix:
        p = p.with_suffix(".v")
    if not p.exists():
        avail = sorted(v.name for v in lib_dir.glob("*.v"))
        return (f"Error: library file not found: {p}\n"
                f"Available in lib/: {avail or '(empty)'}")
    try:
        return p.read_text(errors="replace")[:30000]
    except OSError as e:
        return f"Error reading {p}: {e}"


def search_in_files(args: dict) -> str:
    """Plain-text recursive search across ``path`` for ``query``."""
    query = args.get("query", "")
    root = Path(args.get("path", "."))
    pattern = args.get("file_pattern", "*.v")
    limit = int(args.get("limit", 50))
    if not query:
        return "Error: search_in_files requires 'query'"
    if not root.exists():
        return f"Error: path not found: {root}"

    results: list[str] = []
    for p in root.rglob(pattern):
        if not p.is_file():
            continue
        try:
            for i, line in enumerate(p.read_text(errors="replace").splitlines(), 1):
                if query in line:
                    results.append(f"{p}:{i}: {line.strip()[:200]}")
                    if len(results) >= limit:
                        break
        except OSError:
            continue
        if len(results) >= limit:
            break
    if not results:
        return f"No matches for {query!r} under {root}"
    return "\n".join(results)


TOOL_SCHEMAS: dict[str, dict[str, Any]] = {
    "read_file": {
        "description": "Read a file, optionally constrained to a 1-based inclusive line range.",
        "input_schema": {
            "type": "object",
            "properties": {
                "path": {"type": "string"},
                "start_line": {"type": "integer"},
                "end_line": {"type": "integer"},
                "max_chars": {"type": "integer"},
            },
            "required": ["path"],
        },
    },
    "write_file": {
        "description": "Write content to a file (overwrites if exists).",
        "input_schema": {
            "type": "object",
            "properties": {
                "path": {"type": "string"},
                "content": {"type": "string"},
            },
            "required": ["path", "content"],
        },
    },
    "list_dir": {
        "description": "List the contents of a directory.",
        "input_schema": {
            "type": "object",
            "properties": {"path": {"type": "string"}},
            "required": ["path"],
        },
    },
    "read_coq_lib": {
        "description": "Read a project-local `lib/<name>.v` file by module name.",
        "input_schema": {
            "type": "object",
            "properties": {"name": {"type": "string"}},
            "required": ["name"],
        },
    },
    "search_in_files": {
        "description": "Plain-text recursive search across the project.",
        "input_schema": {
            "type": "object",
            "properties": {
                "query": {"type": "string"},
                "path": {"type": "string"},
                "file_pattern": {"type": "string"},
                "limit": {"type": "integer"},
            },
            "required": ["query"],
        },
    },
}
