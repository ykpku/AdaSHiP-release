"""Compatibility shim auto-loaded by the ``rocq-mcp`` subprocess.

Python imports ``sitecustomize`` automatically at interpreter startup.  By
prepending this file's directory to ``PYTHONPATH`` when we spawn ``rocq-mcp``
(see :class:`mcp_client.rocq_client.RocqMCPClient`), this module
runs *before* ``pytanque`` is touched and patches its JSON serializer.

Why we need it
--------------
LLM4Rocq's ``pytanque`` v0.2.2 writes ``Position`` payloads as

    {"line": <int>, "character": <int>}

but ``pet`` (rocq-lsp >= 0.2.3) deserialises ``Position`` as
``Lsp.JLang.Point.t`` which is a record requiring three fields:
``line``, ``character`` and ``offset``.  Whenever pytanque sends a
``Position`` -- in particular through ``petanque/get_state_at_pos``,
the backbone of every ``rocq_query`` call -- the OCaml side fails to
parse the request and bubbles up the cryptic error string
``JLang.Point.t.offset``.

The OCaml protocol itself uses ``-1`` as the "unknown offset" sentinel
(see ``lsp/jLang.ml``'s ``vnoc`` helper), so we stamp the same value.
The patch is idempotent and a no-op when pytanque is missing or has
already grown the field upstream.
"""

from __future__ import annotations

_PATCH_FLAG = "_prover_agent_offset_patch_applied"


def _apply_pytanque_offset_patch() -> None:
    try:
        from pytanque import protocol as _pp  # type: ignore[import-not-found]
    except Exception:
        return

    position_cls = getattr(_pp, "Position", None)
    if position_cls is None:
        return
    if getattr(position_cls, _PATCH_FLAG, False):
        return

    orig_to_json = getattr(position_cls, "to_json", None)
    if orig_to_json is None:
        return

    def _patched_to_json(self):  # type: ignore[no-untyped-def]
        payload = orig_to_json(self)
        if isinstance(payload, dict) and "offset" not in payload:
            payload["offset"] = -1
        return payload

    position_cls.to_json = _patched_to_json  # type: ignore[assignment]
    setattr(position_cls, _PATCH_FLAG, True)


_apply_pytanque_offset_patch()
