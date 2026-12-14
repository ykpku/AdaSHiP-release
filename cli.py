"""Interactive REPL for AdaSHiP.

Commands
--------

* ``list`` / ``ls``            — show all *_proof_manual.v files and the
                                  theorems still marked ``Admitted.``
* ``show <func>``              — pretty-print the current stored idea for
                                  a given function
* ``prove <func> [thm]``       — prove a single file (optionally restrict
                                  to one theorem inside it)
* ``prove-all``                — run the batch loop over everything pending
* ``config``                   — dump the resolved configuration
* ``verbose on|off``           — toggle debug logging
* ``exit`` / ``quit``          — leave the REPL

The CLI deliberately stays thin; all proving logic lives in
:mod:`agents.orchestrator`.
"""

from __future__ import annotations

import argparse
import logging
import shlex
import sys
from pathlib import Path

from agent import build_agent, ProverAgent, ProofResult
from config import settings
from storage.idea_store import IdeaStore
from tools.proof_tools import extract_admitted_lemma_names

log = logging.getLogger("adaship.cli")


# ---------------------------------------------------------------------------
# Event renderer
# ---------------------------------------------------------------------------


def _make_event_logger(verbose: bool = False):
    def _evt(name: str, payload: dict) -> None:
        if name == "step.tactic":
            tac = (payload.get("tactic") or "").replace("\n", " ⏎ ")
            print(f"      [tactic] {tac}")
        elif name == "step.judgment":
            print(f"      [judge ] {payload.get('verdict')} — {payload.get('reason', '')[:120]}")
        elif name == "theorem.start":
            print(f"\n▶ {payload.get('theorem')}")
        elif name == "theorem.plan":
            print(f"  plan: {payload.get('steps')} steps  (idea={payload.get('idea_path')})")
        elif name == "step.start":
            print(f"  • Step {payload.get('step')}  {payload.get('desc', '')[:90]}")
        elif name == "step.done":
            print("      ✓ done")
        elif name == "step.done_revised":
            print("      ✓ done (plan revised)")
        elif name == "step.rollback":
            print(
                f"      ↶ rollback: step {payload.get('from_step')} → "
                f"before step {payload.get('to_step')}"
            )
        elif name == "step.search_alignment":
            print(
                f"      [search] {payload.get('category')}: "
                f"{(payload.get('detail') or '')[:120]}"
            )
        elif name == "step.needs_plan_revision":
            print(
                f"      ⤴ prove-agent escalated step {payload.get('step')} "
                f"to revise_idea: {(payload.get('reason') or '')[:140]}"
            )
        elif name == "theorem.done":
            print(f"  ✅ proved ({payload.get('tactics')} tactics)")
        elif name == "theorem.giveup":
            print(f"  ❌ gave up after {payload.get('iterations')} iterations")
        elif name == "file.compile_ok":
            print(f"🎉 file compiles: {payload.get('file')}")
        elif name == "file.compile_failed":
            print("💥 file compile failed")
        elif verbose:
            print(f"[{name}] {payload}")
    return _evt


# ---------------------------------------------------------------------------
# Command implementations
# ---------------------------------------------------------------------------


def _cmd_list(agent: ProverAgent) -> None:
    files = agent.project.pending_proof_files()
    if not files:
        print("(no *_proof_manual.v / *_strategy_proof.v files found)")
        return
    for f in files:
        try:
            text = f.read_text(encoding="utf-8")
        except OSError:
            text = ""
        admitted = extract_admitted_lemma_names(text)
        func = agent.project.func_name_of(f)
        marker = f"{len(admitted):>3} pending" if admitted else "   ✓ done"
        print(f"  [{marker}] {func}   ({f})")
        for name in admitted:
            print(f"              • {name}")


def _cmd_show(agent: ProverAgent, func: str, thm: str | None) -> None:
    store: IdeaStore = agent.orchestrator.store
    if thm:
        idea = store.load(func, thm)
        if idea is None:
            print(f"(no stored idea for {func}/{thm})")
            return
        print(store.path_for(func, thm).read_text(encoding="utf-8"))
        return
    # List all ideas under func
    for p in store.list_all():
        try:
            if p.parent.name == func:
                print(p)
        except OSError:
            pass


def _cmd_prove(agent: ProverAgent, func: str, thm: str | None,
               skip_prebuild: bool) -> None:
    files = agent.project.pending_proof_files()
    target: Path | None = None
    for f in files:
        name = agent.project.func_name_of(f)
        if name == func or name.endswith("/" + func):
            target = f
            break
    if target is None:
        print(f"(no proof file matches func={func!r})")
        return
    only = [thm] if thm else None
    r: ProofResult = agent.prove_file(
        target, skip_prebuild=skip_prebuild, only_theorems=only
    )
    _print_result(r)


def _cmd_prove_all(agent: ProverAgent, skip_prebuild: bool) -> None:
    for f in agent.project.pending_proof_files():
        print(f"\n=== {f} ===")
        r = agent.prove_file(f, skip_prebuild=skip_prebuild)
        _print_result(r)


def _cmd_config(config_path: Path | None = None) -> None:
    cfg = settings.get_all(config_path)
    # The loader flattens YAML keys. MCP environment variables can contain
    # credentials under arbitrary names, so hide their values as a group.
    for key, value in sorted(cfg.items()):
        if key in {"llm.api_key", "rocq_mcp.env"} or key.startswith("rocq_mcp.env."):
            if value:
                value = "[redacted]"
        print(f"  {key} = {value}")


def _print_result(r: ProofResult) -> None:
    done = sum(1 for o in r.outcomes if o.status == "completed")
    rolled_back = sum(1 for o in r.outcomes if getattr(o, "rollbacks", 0))
    escalated = sum(1 for o in r.outcomes if getattr(o, "prove_escalations", 0))
    print(f"\nResult for {r.file}:")
    print(f"  file_compiles = {r.file_compiles}")
    print(f"  theorems      = {done}/{len(r.outcomes)} completed")
    if rolled_back:
        print(f"  rollbacks     = {rolled_back} theorem(s) used step rollback")
    if escalated:
        print(
            f"  escalations   = {escalated} theorem(s) had prove-agent NEEDS_PLAN_REVISION"
        )
    for o in r.outcomes:
        mark = "✅" if o.status == "completed" else "❌"
        rb = getattr(o, "rollbacks", 0) or 0
        rb_tag = (
            f"   ↶ rollback {o.rollback_from_step}→{o.rollback_to_step}"
            if rb
            else ""
        )
        esc = getattr(o, "prove_escalations", 0) or 0
        esc_tag = f"   ⤴ escalations={esc}" if esc else ""
        print(f"    {mark} {o.theorem}  ({o.iterations} iters)"
              + rb_tag
              + esc_tag
              + (f"   — {o.error}" if o.error else ""))


# ---------------------------------------------------------------------------
# REPL
# ---------------------------------------------------------------------------


def _repl(agent_holder: dict, verbose_flag: dict) -> None:
    print("AdaSHiP interactive CLI.  Type 'help' for commands.")
    while True:
        try:
            raw = input("adaship> ").strip()
        except (EOFError, KeyboardInterrupt):
            print()
            return
        if not raw:
            continue
        parts = shlex.split(raw)
        cmd, args = parts[0].lower(), parts[1:]

        if cmd in ("exit", "quit"):
            return
        if cmd in ("help", "?"):
            print(__doc__)
            continue
        if cmd == "verbose":
            if not args or args[0] not in ("on", "off"):
                print("usage: verbose on|off")
                continue
            verbose_flag["v"] = args[0] == "on"
            logging.getLogger().setLevel(
                logging.DEBUG if verbose_flag["v"] else logging.INFO
            )
            # Rebuild agent with new event renderer
            agent_holder["agent"] = build_agent(
                config_path=agent_holder.get("config_path"),
                on_event=_make_event_logger(verbose_flag["v"]),
            )
            continue

        agent: ProverAgent = agent_holder["agent"]

        try:
            if cmd in ("list", "ls"):
                _cmd_list(agent)
            elif cmd == "show":
                if not args:
                    print("usage: show <func> [theorem]")
                else:
                    _cmd_show(agent, args[0], args[1] if len(args) > 1 else None)
            elif cmd == "prove":
                if not args:
                    print("usage: prove <func> [theorem]")
                else:
                    _cmd_prove(agent, args[0], args[1] if len(args) > 1 else None,
                               skip_prebuild=False)
            elif cmd in ("prove-all", "proveall"):
                _cmd_prove_all(agent, skip_prebuild=False)
            elif cmd == "config":
                _cmd_config(agent_holder.get("config_path"))
            else:
                print(f"unknown command: {cmd}  (type 'help')")
        except Exception as e:  # pragma: no cover
            log.exception("command failed: %s", e)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="AdaSHiP interactive CLI")
    parser.add_argument("--config", help="YAML config file")
    args = parser.parse_args(argv)

    logging.basicConfig(level=logging.INFO, format="%(message)s")
    verbose = {"v": False}
    config_path = Path(args.config) if args.config else None
    agent = build_agent(
        config_path=config_path,
        on_event=_make_event_logger(verbose["v"]),
    )
    holder = {"agent": agent, "config_path": config_path}
    _repl(holder, verbose)
    return 0


if __name__ == "__main__":
    sys.exit(main())
