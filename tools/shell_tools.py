"""
Shell execution tool. Kept for debugging / escape-hatch usage; the core
Phase-3 proof loop never uses it.
"""
from __future__ import annotations

import subprocess


def run_shell(args: dict) -> str:
    """Execute a shell command and return its output."""
    command = args.get("command", "")
    timeout = int(args.get("timeout", 60))
    if not command:
        return "Error: run_shell requires 'command'"
    try:
        result = subprocess.run(
            command, shell=True, capture_output=True, text=True, timeout=timeout,
        )
        parts: list[str] = []
        if result.stdout:
            parts.append(result.stdout)
        if result.stderr:
            parts.append("STDERR:\n" + result.stderr)
        if result.returncode != 0:
            parts.append(f"(exit code: {result.returncode})")
        return "\n".join(parts).strip() or "(no output)"
    except subprocess.TimeoutExpired:
        return f"Command timed out after {timeout}s"
    except Exception as e:
        return f"Error: {e}"
