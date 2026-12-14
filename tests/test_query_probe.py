"""Tests for the empty-Search → auto-Print fallback.

Coq's ``Search c`` only lists lemmas whose statement mentions ``c``; when
``c`` is a wrapper definition (e.g. ``store_undef_char_array_rec`` unfolding
to ``store_undef_array_rec``) the search is legitimately empty even though
``Print c`` works. The orchestrator must then feed the definition body back
so the agent can redirect the Search to the underlying constant.
"""

from __future__ import annotations

from pathlib import Path

import pytest

from agents.orchestrator import Orchestrator, _bare_search_identifier
from storage.idea_store import IdeaStore


def test_bare_search_identifier_matches_single_constant():
    assert _bare_search_identifier("Search store_undef_char_array_rec.") == (
        "store_undef_char_array_rec"
    )
    assert _bare_search_identifier("  Search Foo.Bar.baz  ") == "Foo.Bar.baz"


def test_bare_search_identifier_rejects_patterns_and_multi_term():
    assert _bare_search_identifier("Search store_char_array_rec divide.") == ""
    assert _bare_search_identifier('Search "divide".') == ""
    assert _bare_search_identifier("Search (_ ** _).") == ""
    assert _bare_search_identifier("Print store_undef_char_array_rec.") == ""
    assert _bare_search_identifier("Check foo.") == ""


class _QueryResult:
    def __init__(self, output, success=True):
        self.data = {"success": success, "output": output}
        self.text = output
        self.success = success
        self.error_message = ""


class _PrintClient:
    def __init__(self, print_output):
        self._print_output = print_output
        self.queries = []

    def rocq_query(self, command, **_kw):
        self.queries.append(command)
        return _QueryResult(self._print_output)


class _StubProject:
    verify_root = Path(".")


class _StubPipeline:
    project = _StubProject()


def _make_orch(tmp_path):
    return Orchestrator(
        idea_agent=object(),
        prove_agent=object(),
        pipeline=_StubPipeline(),
        idea_store=IdeaStore(str(tmp_path / "ideas")),
        rocq_config={},
        eval_config={},
        memory_manager=None,
    )


def test_print_probe_returns_definition_with_redirect_hint(tmp_path):
    orch = _make_orch(tmp_path)
    client = _PrintClient(
        "store_undef_char_array_rec =\n"
        "fun (x : addr) (lo hi : Z) =>\n"
        "store_undef_array_rec (fun ...) x lo hi (Z.to_nat (hi - lo))"
    )
    out = orch._print_probe_for_empty_search(
        client=client, manual_path=tmp_path / "m.v",
        query="Search store_undef_char_array_rec.",
    )
    assert client.queries == ["Print store_undef_char_array_rec."]
    assert "store_undef_array_rec" in out
    assert "底层头常量" in out


def test_print_probe_skips_non_bare_searches(tmp_path):
    orch = _make_orch(tmp_path)
    client = _PrintClient("whatever")
    out = orch._print_probe_for_empty_search(
        client=client, manual_path=tmp_path / "m.v",
        query='Search "merge" store_array.',
    )
    assert out == ""
    assert client.queries == []


def test_print_probe_swallows_empty_print(tmp_path):
    orch = _make_orch(tmp_path)
    client = _PrintClient("(no output)")
    out = orch._print_probe_for_empty_search(
        client=client, manual_path=tmp_path / "m.v",
        query="Search foo.",
    )
    assert out == ""


if __name__ == "__main__":
    raise SystemExit(pytest.main([__file__, "-q"]))
