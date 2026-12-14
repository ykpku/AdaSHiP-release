"""
LLM output parsers shared by the Phase-3 prover agent.

Handles three tool-call formats emitted by various proxies:
  1. ````` ```tool_call { ... } ``` ````` JSON fences (canonical)
  2. Anthropic XML: ``<function_calls><invoke name="X">...</invoke></function_calls>``
  3. Bracket style: ``[Calling tool X with args {...}]``

Argument names are normalised via an alias map so that ``AbsolutePath``,
``filepath`` and ``path`` all end up canonical.
"""
from __future__ import annotations

import json
import logging
import re
from typing import List

log = logging.getLogger(__name__)


_ARG_ALIASES: dict[str, str] = {
    "file_path": "path",
    "filepath": "path",
    "filePath": "path",
    "FilePath": "path",
    "AbsolutePath": "path",
    "absolute_path": "path",
    "absolutePath": "path",
    "dir_path": "path",
    "DirectoryPath": "path",
    "directory_path": "path",
    "directoryPath": "path",
    "Path": "path",
    "lib_path": "path",
    "Keyword": "keyword",
    "kw": "keyword",
    "Query": "query",
    "q": "query",
    "Source": "source",
    "src": "source",
    "Problem": "problem",
    "Command": "command",
    "Cmd": "command",
    "Content": "content",
    "Body": "content",
    "text": "content",
    "FuncName": "func_name",
    "function_name": "func_name",
    "Function": "func_name",
    "startLine": "start_line",
    "StartLine": "start_line",
    "endLine": "end_line",
    "EndLine": "end_line",
    "MaxChars": "max_chars",
    "max_size": "max_chars",
    "module_path": "name",
    "ModulePath": "name",
    "lib_name": "name",
    "file_name": "file",
    "File": "file",
    "theoremName": "theorem_name",
    "TheoremName": "theorem_name",
    "preambleTactics": "preamble_tactics",
    "PreambleTactics": "preamble_tactics",
    "extraFlags": "extra_flags",
}


def normalize_args(args: dict) -> dict:
    if not isinstance(args, dict):
        return {}
    out: dict = {}
    for k, v in args.items():
        canonical = _ARG_ALIASES.get(k, k)
        if canonical not in out:
            out[canonical] = v
    return out


_INVOKE_RE = re.compile(
    r"<invoke\s+name=[\"']([^\"']+)[\"']\s*>(.*?)</invoke>",
    re.DOTALL | re.IGNORECASE,
)
_PARAM_RE = re.compile(
    r"<parameter\s+name=[\"']([^\"']+)[\"']\s*>(.*?)</parameter>",
    re.DOTALL | re.IGNORECASE,
)
_BRACKET_HEAD_RE = re.compile(
    r"\[Calling tool\s+([A-Za-z_][A-Za-z0-9_]*)\s+with args\s+",
    re.IGNORECASE,
)


def _balanced_json_slice(text: str, start: int) -> tuple[int, int] | None:
    if start >= len(text):
        return None
    open_ch = text[start]
    if open_ch not in "{[":
        return None
    close_ch = "}" if open_ch == "{" else "]"
    depth = 0
    in_str = False
    esc = False
    for i in range(start, len(text)):
        ch = text[i]
        if in_str:
            if esc:
                esc = False
            elif ch == "\\":
                esc = True
            elif ch == '"':
                in_str = False
            continue
        if ch == '"':
            in_str = True
        elif ch == open_ch:
            depth += 1
        elif ch == close_ch:
            depth -= 1
            if depth == 0:
                return start, i + 1
    return None


def _extract_bracket_tool_calls(content: str) -> List[dict]:
    calls: List[dict] = []
    for head in _BRACKET_HEAD_RE.finditer(content):
        name = head.group(1)
        json_start = head.end()
        while json_start < len(content) and content[json_start] in " \t":
            json_start += 1
        sl = _balanced_json_slice(content, json_start)
        if sl is None:
            continue
        s, e = sl
        try:
            args = json.loads(content[s:e])
        except json.JSONDecodeError:
            continue
        if isinstance(args, dict):
            calls.append({"name": name, "arguments": args})
    return calls


def _extract_xml_tool_calls(content: str) -> List[dict]:
    calls: List[dict] = []
    for inv in _INVOKE_RE.finditer(content):
        name = inv.group(1).strip()
        body = inv.group(2)
        args: dict = {}
        for p in _PARAM_RE.finditer(body):
            key = p.group(1).strip()
            raw = p.group(2).strip()
            if raw and raw[0] in "[{\"" or raw in ("true", "false", "null") or raw.lstrip("-").isdigit():
                try:
                    raw = json.loads(raw)
                except (json.JSONDecodeError, ValueError):
                    pass
            args[key] = raw
        calls.append({"name": name, "arguments": args})
    return calls


def extract_tool_calls(content: str) -> List[dict]:
    """Extract tool calls from LLM output in any of the supported formats."""
    calls: List[dict] = []

    marker = "```tool_call"
    idx = 0
    while True:
        start = content.find(marker, idx)
        if start == -1:
            break
        json_start = start + len(marker)
        end = content.find("```", json_start)
        if end == -1:
            break
        raw = content[json_start:end].strip()
        if "</" in raw:
            raw = raw[: raw.find("</")].rstrip()
        try:
            parsed = json.loads(raw)
            if "name" in parsed:
                if "arguments" in parsed:
                    parsed["arguments"] = normalize_args(parsed["arguments"])
                calls.append(parsed)
        except json.JSONDecodeError:
            log.warning("Bad tool_call JSON: %s", raw[:200])
        idx = end + 3

    if "<invoke" in content:
        for c in _extract_xml_tool_calls(content):
            c["arguments"] = normalize_args(c.get("arguments", {}))
            calls.append(c)

    if "[Calling tool" in content:
        for c in _extract_bracket_tool_calls(content):
            c["arguments"] = normalize_args(c.get("arguments", {}))
            calls.append(c)

    return calls


def extract_code_block(content: str, lang: str = "") -> str:
    marker = f"```{lang}"
    start = content.find(marker)
    if start == -1:
        marker = "```"
        start = content.find(marker)
    if start == -1:
        return content
    code_start = content.find("\n", start)
    if code_start == -1:
        return ""
    end = content.find("```", code_start + 1)
    if end == -1:
        return content[code_start + 1:]
    return content[code_start + 1:end].strip()
