"""A tiny, dependency-free proof-progress bar for ``run.py``.

Renders a single self-overwriting line on a stream (stderr by default), e.g.::

    proving |█████████████░░░░░░░░░░░░░░░░| 13/30 thms (43%) ok=11 fail=2 files 2/5 1m05s

Works for both the serial path (driven directly from the orchestrator
``on_event`` callback) and the parallel path (workers run in separate
processes and report theorem/file completions back through a
``multiprocessing`` queue that a parent-side drain thread feeds into the
tracker).

The tracker is intentionally robust:

* it is a no-op when ``enabled`` is false (e.g. piped/non-interactive output
  or ``--no-progress``);
* every method is guarded so a rendering hiccup can never crash a run.
"""

from __future__ import annotations

import sys
import threading
import time
from typing import TextIO


def _fmt_duration(seconds: float) -> str:
    seconds = int(max(0, seconds))
    h, rem = divmod(seconds, 3600)
    m, s = divmod(rem, 60)
    if h:
        return f"{h}h{m:02d}m{s:02d}s"
    if m:
        return f"{m}m{s:02d}s"
    return f"{s}s"


class ProgressTracker:
    """Thread-safe single-line progress bar for proof runs."""

    def __init__(
        self,
        total_theorems: int,
        total_files: int,
        *,
        enabled: bool = True,
        stream: TextIO | None = None,
        width: int = 28,
        label: str = "proving",
    ) -> None:
        self.total_theorems = max(0, int(total_theorems))
        self.total_files = max(0, int(total_files))
        self._stream = stream or sys.stderr
        self.width = max(8, int(width))
        self.label = label
        # Only draw when attached to a real terminal; otherwise stay silent so
        # logs/pipes don't fill up with carriage-return spam.
        self.enabled = bool(enabled) and bool(getattr(self._stream, "isatty", lambda: False)())
        self._lock = threading.Lock()
        self._start = time.time()
        self.done_theorems = 0
        self.ok_theorems = 0
        self.failed_theorems = 0
        self.done_files = 0
        self._last_len = 0
        self._closed = False

    # ------------------------------------------------------------------
    # Mutators
    # ------------------------------------------------------------------
    def theorem_result(self, status: str) -> None:
        """Record one finished theorem. ``status == 'completed'`` counts as ok."""
        with self._lock:
            self.done_theorems += 1
            if str(status) == "completed":
                self.ok_theorems += 1
            else:
                self.failed_theorems += 1
            self._render_locked()

    def file_result(self) -> None:
        with self._lock:
            self.done_files += 1
            self._render_locked()

    def refresh(self) -> None:
        with self._lock:
            self._render_locked()

    # ------------------------------------------------------------------
    # Rendering
    # ------------------------------------------------------------------
    def _bar(self) -> str:
        total = self.total_theorems
        done = min(self.done_theorems, total) if total else self.done_theorems
        frac = (done / total) if total else 0.0
        filled = int(round(frac * self.width))
        filled = min(self.width, max(0, filled))
        return "█" * filled + "░" * (self.width - filled)

    def _line(self) -> str:
        total = self.total_theorems
        # Display-only clamp: never render more than 100% even if event
        # accounting overshoots the pre-scanned total.
        done = min(self.done_theorems, total) if total else self.done_theorems
        pct = (done / total * 100) if total else 0.0
        elapsed = _fmt_duration(time.time() - self._start)
        thm = f"{done}/{total}" if total else f"{done}"
        files = f"{self.done_files}/{self.total_files}" if self.total_files else f"{self.done_files}"
        return (
            f"{self.label} |{self._bar()}| {thm} thms ({pct:3.0f}%) "
            f"ok={self.ok_theorems} fail={self.failed_theorems} "
            f"files {files} {elapsed}"
        )

    def _render_locked(self) -> None:
        if not self.enabled or self._closed:
            return
        try:
            line = self._line()
            pad = max(0, self._last_len - len(line))
            self._stream.write("\r" + line + (" " * pad))
            self._stream.flush()
            self._last_len = len(line)
        except Exception:
            # Never let progress rendering break a run.
            self.enabled = False

    def close(self) -> None:
        with self._lock:
            if self._closed:
                return
            self._closed = True
            if not self.enabled:
                return
            try:
                # Leave the final bar on screen, then move to a fresh line.
                self._stream.write("\r" + self._line())
                self._stream.write("\n")
                self._stream.flush()
            except Exception:
                pass

    # Context-manager sugar.
    def __enter__(self) -> "ProgressTracker":
        self.refresh()
        return self

    def __exit__(self, *exc) -> None:
        self.close()
