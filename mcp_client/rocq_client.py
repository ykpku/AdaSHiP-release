"""Minimal JSON-RPC 2.0 stdio client for ``rocq-mcp``.

FastMCP servers run over stdio using newline-delimited JSON-RPC 2.0.  We
speak that protocol directly instead of pulling in the full ``mcp``
Python SDK — it keeps the dependency footprint small and makes the
connection lifecycle explicit.

Typical usage::

    with RocqMCPClient.launch(config) as cli:
        state = cli.start(file="foo.v", theorem="bar")
        res   = cli.check("intros. auto.", from_state=state.state_id)
        if res.proof_finished:
            ...

All tool wrappers return structured Python objects (``ProofState`` /
``ToolCallResult``) so the agents never need to understand the raw MCP
content layout.
"""

from __future__ import annotations

import json
import os
import queue
import re
import shutil
import subprocess
import threading
import time
import uuid
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Iterable

__all__ = [
    "RocqMCPClient",
    "RocqMCPError",
    "ProofState",
    "ToolCallResult",
]


# ---------------------------------------------------------------------------
# Errors & data classes
# ---------------------------------------------------------------------------


class RocqMCPError(RuntimeError):
    """Raised on transport failures or explicit JSON-RPC error responses."""


@dataclass
class ToolCallResult:
    """Normalised result of an MCP ``tools/call``.

    ``data`` holds the structured JSON dict returned by rocq-mcp tools.
    ``text`` is the raw text representation (fallback when a server
    returns only a text content block).  ``is_error`` is True when the
    server marked the call as errored *or* the tool itself returned
    ``success=False``.
    """

    name: str
    data: dict[str, Any] = field(default_factory=dict)
    text: str = ""
    is_error: bool = False

    @property
    def success(self) -> bool:
        if self.is_error:
            return False
        if "success" in self.data:
            return bool(self.data["success"])
        return True

    @property
    def error_message(self) -> str:
        if isinstance(self.data.get("error"), str):
            return self.data["error"]
        if self.is_error and self.text:
            return self.text
        return ""


_COQ_COMMENT = re.compile(r"\(\*.*?\*\)", re.S)


def _seal_trailing_brace(body: str) -> str:
    """Make a body ending in ``}`` end with a sentence-terminating dot.

    rocq-mcp splits ``rocq_check`` bodies on sentence-ending dots and drops
    any trailing text without one, so a final ``}`` would never run and the
    proof would silently stay focused. ``all: idtac.`` is a no-op that also
    succeeds when no goals remain.
    """
    if _COQ_COMMENT.sub("", body).rstrip().endswith("}"):
        return body.rstrip() + "\nall: idtac."
    return body


@dataclass
class ProofState:
    """Lightweight view of an interactive rocq-mcp proof state.

    ``rocq-mcp`` returns each state's ``goals`` as a single pretty-printed
    string (see ``rocq_mcp.interactive._format_goals``): hypotheses first,
    ``|-`` separator, then the conclusion; multiple goals are separated by
    ``"Goal N:"`` headers and blank lines.  We keep it as a string and
    expose :meth:`format_goals` / :attr:`goal_count` as cheap views.
    """

    state_id: int | None
    goals: str = ""
    proof_finished: bool = False
    proof_tactics: list[str] = field(default_factory=list)
    proof_hint: str = ""
    stale_warning: str = ""
    feedback: Any = None
    raw: dict[str, Any] = field(default_factory=dict)

    @property
    def goal_count(self) -> int:
        """Best-effort count: 0 when empty, else 1 + # of ``Goal N:`` headers."""
        s = (self.goals or "").strip()
        if not s:
            return 0
        if s.lower().rstrip(".") in {
            "no goals remaining",
            "no remaining goals",
            "proof finished",
        }:
            return 0
        # rocq-mcp only emits ``Goal N:`` headers when there are >=2 goals.
        import re as _re
        n = len(_re.findall(r"^\s*Goal\s+\d+\s*:", s, flags=_re.MULTILINE))
        return n if n >= 2 else 1

    def format_goals(self, max_goals: int | None = None, max_chars: int = 4000) -> str:
        """Return the pretty-printed goals, optionally truncated.

        ``max_goals`` keeps only the first N goals when multiple are present.
        ``max_chars`` is a hard character cap to protect the LLM context.
        """
        s = (self.goals or "").strip()
        if not s:
            if self.proof_finished:
                return "(proof finished — no remaining goals)"
            return "(no goals reported)"
        if s.lower().rstrip(".") in {
            "no goals remaining",
            "no remaining goals",
            "proof finished",
        }:
            return "(proof finished — no remaining goals)"

        if max_goals is not None and max_goals > 0 and self.goal_count > max_goals:
            import re as _re
            # Split on ``Goal N:`` headers while keeping them with their block.
            parts = _re.split(r"(?m)(?=^\s*Goal\s+\d+\s*:)", s)
            # First part may be empty if the text starts with a header.
            parts = [p for p in parts if p.strip()]
            kept = parts[:max_goals]
            remaining = self.goal_count - max_goals
            trailer = f"\n\n... ({remaining} more goals not shown)"
            s = "\n".join(p.rstrip() for p in kept) + trailer

        if len(s) > max_chars:
            s = s[:max_chars] + f"\n... (truncated, {len(s)} chars total)"
        return s


# ---------------------------------------------------------------------------
# Client
# ---------------------------------------------------------------------------


class RocqMCPClient:
    """JSON-RPC 2.0 stdio client for rocq-mcp.

    The client owns the subprocess lifetime; use as a context manager to
    guarantee clean shutdown::

        with RocqMCPClient.launch(cfg, workspace="/abs/path") as cli:
            ...
    """

    PROTOCOL_VERSION = "2025-06-18"

    # ------------------------------------------------------------------
    # Construction / lifecycle
    # ------------------------------------------------------------------

    def __init__(
        self,
        command: str,
        args: list[str] | None = None,
        env: dict[str, str] | None = None,
        workspace: str | None = None,
        startup_timeout: int = 30,
        request_timeout: int = 120,
    ) -> None:
        self._command = command
        self._args = list(args or [])
        self._extra_env = dict(env or {})
        self._workspace = workspace
        self._startup_timeout = startup_timeout
        self._request_timeout = request_timeout

        self._proc: subprocess.Popen | None = None
        self._reader: threading.Thread | None = None
        self._stderr_reader: threading.Thread | None = None
        self._pending: dict[str | int, queue.Queue] = {}
        self._lock = threading.Lock()
        self._closed = False
        self._available_tools: list[str] = []
        self._stderr_buf: list[str] = []

    @classmethod
    def launch(
        cls,
        config: dict | None = None,
        *,
        workspace: str | None = None,
    ) -> "RocqMCPClient":
        """Convenience constructor that reads settings from config dict."""
        cfg = config or {}
        cli = cls(
            command=cfg.get("command", "rocq-mcp"),
            args=cfg.get("args", []),
            env=cfg.get("env", {}),
            workspace=workspace,
            startup_timeout=int(cfg.get("startup_timeout", 30)),
            request_timeout=int(cfg.get("request_timeout", 120)),
        )
        # Pet timeout lives in env vars understood by rocq-mcp itself.
        pet_timeout = cfg.get("pet_timeout")
        if pet_timeout:
            cli._extra_env.setdefault("ROCQ_PET_TIMEOUT", str(pet_timeout))
        cli.start()
        return cli

    def __enter__(self) -> "RocqMCPClient":
        if self._proc is None:
            self.start()
        return self

    def __exit__(self, exc_type, exc, tb) -> None:
        self.close()

    # ------------------------------------------------------------------
    # Low-level transport
    # ------------------------------------------------------------------

    def start(self) -> None:
        """Spawn the rocq-mcp subprocess and complete MCP handshake."""
        if self._proc is not None:
            return

        cmd = self._resolve_command()

        env = os.environ.copy()
        if self._workspace:
            env["ROCQ_WORKSPACE"] = self._workspace
        env.update(self._extra_env)

        # Compat shim: patch ``pytanque.Position.to_json`` inside the
        # rocq-mcp subprocess to emit ``offset: -1`` (see
        # ``mcp_client/_pytanque_compat/sitecustomize.py`` for the gory
        # details).  We prepend the patch directory to PYTHONPATH so the
        # interpreter auto-imports our ``sitecustomize`` at startup.
        patch_dir = str(Path(__file__).resolve().parent / "_pytanque_compat")
        existing_pp = env.get("PYTHONPATH", "")
        env["PYTHONPATH"] = (
            patch_dir + (os.pathsep + existing_pp if existing_pp else "")
        )

        try:
            self._proc = subprocess.Popen(
                cmd,
                stdin=subprocess.PIPE,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                env=env,
                text=True,
                bufsize=1,  # line buffered
                cwd=self._workspace or None,
            )
        except FileNotFoundError as e:
            raise RocqMCPError(
                f"Failed to launch rocq-mcp ({' '.join(cmd)!r}): {e}. "
                "Make sure the 'rocq-mcp' command is on PATH, or set "
                "rocq_mcp.command in config."
            ) from e

        self._reader = threading.Thread(
            target=self._read_loop, name="rocq-mcp-reader", daemon=True
        )
        self._reader.start()
        self._stderr_reader = threading.Thread(
            target=self._stderr_loop, name="rocq-mcp-stderr", daemon=True
        )
        self._stderr_reader.start()

        # --- MCP handshake ---
        init = self._request(
            "initialize",
            {
                "protocolVersion": self.PROTOCOL_VERSION,
                "capabilities": {"tools": {}},
                "clientInfo": {"name": "adaship", "version": "1.0"},
            },
            timeout=self._startup_timeout,
        )
        if "error" in init:
            raise RocqMCPError(f"initialize failed: {init['error']}")

        self._notify("notifications/initialized", {})

        # Prime tool inventory so callers can sanity-check names.
        try:
            tools = self._request("tools/list", {}, timeout=self._startup_timeout)
            result = tools.get("result") or {}
            self._available_tools = [t.get("name", "") for t in result.get("tools", [])]
        except Exception:
            self._available_tools = []

    def close(self) -> None:
        if self._closed:
            return
        self._closed = True
        if self._proc is None:
            return
        try:
            try:
                self._proc.stdin.close()  # type: ignore[union-attr]
            except Exception:
                pass
            try:
                self._proc.wait(timeout=5)
            except subprocess.TimeoutExpired:
                self._proc.terminate()
                try:
                    self._proc.wait(timeout=5)
                except subprocess.TimeoutExpired:
                    self._proc.kill()
        finally:
            self._proc = None

    # ------------------------------------------------------------------
    # Inspection
    # ------------------------------------------------------------------

    @property
    def available_tools(self) -> list[str]:
        return list(self._available_tools)

    # ------------------------------------------------------------------
    # High-level rocq-mcp tool wrappers
    # ------------------------------------------------------------------

    def rocq_start(
        self,
        *,
        file: str = "",
        theorem: str = "",
        workspace: str = "",
        line: int | None = None,
        character: int | None = None,
        preamble: str = "",
        force_restart: bool = False,
    ) -> ProofState:
        args: dict[str, Any] = {
            "file": file,
            "theorem": theorem,
            "workspace": workspace or (self._workspace or ""),
            "preamble": preamble,
            "force_restart": force_restart,
        }
        if line is not None:
            args["line"] = line
        if character is not None:
            args["character"] = character
        res = self.call_tool("rocq_start", args)
        return self._as_proof_state(res)

    def rocq_check(
        self,
        body: str,
        *,
        from_state: int | None = None,
        workspace: str = "",
        timeout: int | None = None,
    ) -> ProofState:
        args: dict[str, Any] = {"body": _seal_trailing_brace(body)}
        if from_state is not None:
            args["from_state"] = from_state
        if workspace:
            args["workspace"] = workspace
        if timeout is not None:
            args["timeout"] = timeout
        res = self.call_tool("rocq_check", args)
        return self._as_proof_state(res)

    def rocq_step_multi(
        self,
        tactics: list[str],
        *,
        from_state: int | None = None,
    ) -> ToolCallResult:
        args: dict[str, Any] = {"tactics": list(tactics)[:20]}
        if from_state is not None:
            args["from_state"] = from_state
        return self.call_tool("rocq_step_multi", args)

    def rocq_query(
        self,
        command: str,
        *,
        preamble: str = "",
        file: str = "",
        workspace: str = "",
        max_results: int | None = None,
    ) -> ToolCallResult:
        args: dict[str, Any] = {"command": command}
        if preamble:
            args["preamble"] = preamble
        if file:
            args["file"] = file
        if workspace:
            args["workspace"] = workspace
        if max_results is not None:
            args["max_results"] = max_results
        return self.call_tool("rocq_query", args)

    def rocq_toc(self, file: str, *, workspace: str = "") -> ToolCallResult:
        args = {"file": file}
        if workspace:
            args["workspace"] = workspace
        return self.call_tool("rocq_toc", args)

    def rocq_assumptions(
        self, name: str, file: str, *, workspace: str = ""
    ) -> ToolCallResult:
        args = {"name": name, "file": file}
        if workspace:
            args["workspace"] = workspace
        return self.call_tool("rocq_assumptions", args)

    def rocq_compile(
        self, source: str, *, workspace: str = ""
    ) -> ToolCallResult:
        args: dict[str, Any] = {"source": source}
        if workspace:
            args["workspace"] = workspace
        return self.call_tool("rocq_compile", args)

    def rocq_compile_file(
        self, file: str, *, workspace: str = ""
    ) -> ToolCallResult:
        args: dict[str, Any] = {"file": file}
        if workspace:
            args["workspace"] = workspace
        return self.call_tool("rocq_compile_file", args)

    def rocq_verify(
        self,
        proof: str,
        problem_name: str,
        *,
        statement: str = "",
        preamble: str = "",
        workspace: str = "",
    ) -> ToolCallResult:
        args: dict[str, Any] = {
            "proof": proof,
            "problem_name": problem_name,
        }
        if statement:
            args["statement"] = statement
        if preamble:
            args["preamble"] = preamble
        if workspace:
            args["workspace"] = workspace
        return self.call_tool("rocq_verify", args)

    # ------------------------------------------------------------------
    # Generic tool dispatch (useful for tests / future tools)
    # ------------------------------------------------------------------

    def call_tool(
        self,
        name: str,
        arguments: dict[str, Any] | None = None,
        *,
        timeout: int | None = None,
    ) -> ToolCallResult:
        if self._proc is None:
            raise RocqMCPError("rocq-mcp client is not started")

        payload = {"name": name, "arguments": arguments or {}}
        resp = self._request(
            "tools/call",
            payload,
            timeout=timeout or self._request_timeout,
        )
        if "error" in resp:
            err = resp["error"]
            return ToolCallResult(
                name=name,
                is_error=True,
                text=str(err),
                data={"error": err.get("message", str(err))},
            )
        result = resp.get("result") or {}
        return self._parse_tool_result(name, result)

    # ------------------------------------------------------------------
    # Internals
    # ------------------------------------------------------------------

    def _resolve_command(self) -> list[str]:
        cmd = self._command.strip()
        if not cmd:
            raise RocqMCPError("rocq_mcp.command is empty")
        # Support shell-style command strings or already-split lists.
        parts = cmd.split() if " " in cmd else [cmd]
        exe = parts[0]
        if shutil.which(exe) is None and not Path(exe).exists():
            raise RocqMCPError(
                f"rocq-mcp binary {exe!r} not found on PATH. Install it "
                f"(e.g. `uv pip install -e /path/to/rocq-mcp`) or update "
                f"rocq_mcp.command."
            )
        return parts + self._args

    def _read_loop(self) -> None:
        assert self._proc is not None and self._proc.stdout is not None
        stdout = self._proc.stdout
        while True:
            line = stdout.readline()
            if not line:
                # Fan out EOF to every waiter so they don't hang forever.
                with self._lock:
                    waiters = list(self._pending.values())
                    self._pending.clear()
                for q in waiters:
                    q.put({"__eof__": True})
                return
            line = line.strip()
            if not line:
                continue
            try:
                msg = json.loads(line)
            except json.JSONDecodeError:
                # rocq-mcp should never emit non-JSON on stdout, but keep
                # going rather than crashing on a stray log line.
                continue
            mid = msg.get("id")
            if mid is None:
                # Notification from server — ignore for now.
                continue
            with self._lock:
                q = self._pending.pop(mid, None)
            if q is not None:
                q.put(msg)

    def _stderr_loop(self) -> None:
        assert self._proc is not None and self._proc.stderr is not None
        stderr = self._proc.stderr
        while True:
            line = stderr.readline()
            if not line:
                return
            self._stderr_buf.append(line.rstrip("\n"))
            # keep memory bounded
            if len(self._stderr_buf) > 500:
                self._stderr_buf = self._stderr_buf[-250:]

    def _send(self, obj: dict) -> None:
        if self._proc is None or self._proc.stdin is None:
            raise RocqMCPError("rocq-mcp subprocess is not alive")
        data = json.dumps(obj, ensure_ascii=False) + "\n"
        try:
            self._proc.stdin.write(data)
            self._proc.stdin.flush()
        except (BrokenPipeError, ValueError) as e:
            raise RocqMCPError(f"rocq-mcp pipe closed: {e}") from e

    def _request(self, method: str, params: dict, *, timeout: int) -> dict:
        rid = uuid.uuid4().hex
        q: queue.Queue = queue.Queue(maxsize=1)
        with self._lock:
            self._pending[rid] = q
        self._send({"jsonrpc": "2.0", "id": rid, "method": method, "params": params})
        try:
            msg = q.get(timeout=timeout)
        except queue.Empty:
            with self._lock:
                self._pending.pop(rid, None)
            raise RocqMCPError(
                f"rocq-mcp request timed out after {timeout}s (method={method}). "
                f"Recent stderr: {self._tail_stderr()}"
            )
        if msg.get("__eof__"):
            raise RocqMCPError(
                f"rocq-mcp closed its stdout while awaiting {method}. "
                f"Recent stderr: {self._tail_stderr()}"
            )
        return msg

    def _notify(self, method: str, params: dict) -> None:
        self._send({"jsonrpc": "2.0", "method": method, "params": params})

    def _tail_stderr(self, n: int = 20) -> str:
        return "\n".join(self._stderr_buf[-n:])

    def _parse_tool_result(self, name: str, result: dict) -> ToolCallResult:
        is_error = bool(result.get("isError"))
        data: dict[str, Any] = {}
        text_bits: list[str] = []

        # New MCP shape: structuredContent carries the typed dict.
        if isinstance(result.get("structuredContent"), dict):
            data = dict(result["structuredContent"])

        for block in result.get("content", []) or []:
            if not isinstance(block, dict):
                continue
            btype = block.get("type")
            if btype == "text":
                text_bits.append(block.get("text", ""))
            elif btype == "json" and isinstance(block.get("data"), dict):
                data = dict(block["data"])

        text = "\n".join(t for t in text_bits if t)

        # Some FastMCP versions put the whole JSON inside a single text block.
        if not data and text:
            candidate = text.strip()
            if candidate.startswith("{") and candidate.endswith("}"):
                try:
                    data = json.loads(candidate)
                except json.JSONDecodeError:
                    pass

        return ToolCallResult(
            name=name,
            data=data,
            text=text,
            is_error=is_error,
        )

    def _as_proof_state(self, res: ToolCallResult) -> ProofState:
        data = res.data or {}
        raw_goals = data.get("goals")
        # rocq-mcp normally returns a pre-formatted string, but be tolerant
        # of legacy/list payloads to avoid crashes on upstream changes.
        if isinstance(raw_goals, list):
            goals_text = "\n\n".join(str(g) for g in raw_goals)
        elif raw_goals is None:
            goals_text = ""
        else:
            goals_text = str(raw_goals)

        state = ProofState(
            state_id=data.get("state_id"),
            goals=goals_text,
            proof_finished=bool(data.get("proof_finished")),
            proof_tactics=list(data.get("proof_tactics") or []),
            proof_hint=data.get("proof_hint", "") or "",
            stale_warning=data.get("stale_warning", "") or "",
            feedback=data.get("feedback"),
            raw=data,
        )
        if not res.success and not state.proof_finished:
            # Surface error text where the idea-agent expects to read it.
            err = res.error_message or data.get("error") or res.text
            if err and "error" not in state.raw:
                state.raw["error"] = err
        return state
