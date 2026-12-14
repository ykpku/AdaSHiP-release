"""Two-agent system for step-by-step theorem proving.

Architecture
------------

* :class:`IdeaAgent` — maintains a *natural-language* proof strategy for
  each theorem.  It generates the initial plan, judges whether each
  observed proof-state transition matches expectations, and revises the
  plan when things go off-script.

* :class:`ProveAgent` — translates the current strategy step into
  concrete Rocq/Coq tactics, submits them through :mod:`mcp_client`, and
  reports the new proof state back.

* :class:`Orchestrator` — wires the two agents together, drives the
  ``rocq-mcp`` interactive session, and persists strategies via
  :mod:`storage.idea_store`.
"""

from agents.idea_agent import IdeaAgent, IdeaJudgment
from agents.prove_agent import ProveAgent, TacticSuggestion
from agents.orchestrator import Orchestrator, ProofResult

__all__ = [
    "IdeaAgent",
    "IdeaJudgment",
    "ProveAgent",
    "TacticSuggestion",
    "Orchestrator",
    "ProofResult",
]
