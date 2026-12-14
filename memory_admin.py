"""Small CLI for reviewing AdaSHiP pattern-memory candidates.

Examples:
  python memory_admin.py --config config.yaml list-pending
  python memory_admin.py --config config.yaml promote failure://foo --confidence 7.5
  python memory_admin.py --config config.yaml reject lemma://bar --reason "too vague"
"""

from __future__ import annotations

import argparse
from pathlib import Path

from config import settings
from memory.review import MemoryReview
from memory.store import MemoryStore


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--config", help="YAML config override")
    sub = parser.add_subparsers(dest="cmd", required=True)

    sub.add_parser("list-pending")

    promote = sub.add_parser("promote")
    promote.add_argument("memory_id")
    promote.add_argument("--confidence", type=float)

    reject = sub.add_parser("reject")
    reject.add_argument("memory_id")
    reject.add_argument("--reason", default="")

    args = parser.parse_args(argv)
    cfg = settings.get_memory_config(Path(args.config) if args.config else None)
    review = MemoryReview(MemoryStore(cfg["root"], initial_confidence=cfg["initial_confidence"]))

    if args.cmd == "list-pending":
        for entry in review.pending():
            warns = "; ".join(entry.warnings) if entry.warnings else "ok"
            print(f"{entry.id}\t{entry.type}\tconfidence={entry.confidence:.1f}\t{warns}\t{entry.path}")
        return 0
    if args.cmd == "promote":
        print(review.promote(args.memory_id, confidence=args.confidence))
        return 0
    if args.cmd == "reject":
        print(review.reject(args.memory_id, reason=args.reason))
        return 0
    return 1


if __name__ == "__main__":
    raise SystemExit(main())

