"""MCP client utilities.

This package contains a minimal JSON-RPC 2.0 stdio client for talking to
MCP servers such as ``rocq-mcp``.  It is used by the prover agent to
drive interactive theorem proving one step at a time.
"""

from mcp_client.rocq_client import (
    RocqMCPClient,
    RocqMCPError,
    ProofState,
    ToolCallResult,
)

__all__ = [
    "RocqMCPClient",
    "RocqMCPError",
    "ProofState",
    "ToolCallResult",
]
