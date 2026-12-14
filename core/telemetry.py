"""Thread-local per-call telemetry storage for agent classes.

``IdeaAgent`` / ``ProveAgent`` / ``Decomposer`` expose their last call's
skill-assembly telemetry through ``last_*`` attributes that the orchestrator
reads immediately after each call. With CHiP hole-level parallelism the same
agent instance is invoked from several worker threads at once, so those
attributes must be per-thread — otherwise one hole's telemetry would be
attributed to another hole's skill session.

``ThreadLocalTelemetry`` is a data descriptor that keeps one value per
``(instance, thread)`` pair while preserving the plain ``self.last_x = v`` /
``self.last_x`` API the agents already use.
"""

from __future__ import annotations

import threading
from typing import Any

__all__ = ["ThreadLocalTelemetry"]


class ThreadLocalTelemetry:
    """Data descriptor whose value is stored per-instance *and* per-thread."""

    __slots__ = ("default", "name")

    def __init__(self, default: Any) -> None:
        # Defaults must be immutable (tuple/int/str) so sharing is safe.
        self.default = default
        self.name = ""

    def __set_name__(self, owner: type, name: str) -> None:
        self.name = name

    def _local(self, obj: Any) -> threading.local:
        # setdefault on the instance dict is atomic under the GIL, so two
        # threads racing to first-touch an instance still share one `local`.
        return obj.__dict__.setdefault("_telemetry_local", threading.local())

    def __get__(self, obj: Any, objtype: type | None = None) -> Any:
        if obj is None:
            return self
        return getattr(self._local(obj), self.name, self.default)

    def __set__(self, obj: Any, value: Any) -> None:
        setattr(self._local(obj), self.name, value)
