from __future__ import annotations

from pathlib import Path

from config import settings
from tools.llm_client import LLMConfig, _build_openai_payload


def test_openai_payload_rewrites_system_role_to_developer():
    cfg = LLMConfig(
        api_key="test-key",
        api_base="https://gateway.example.com",
        model="gpt-4.1",
        system_role="developer",
    )

    url, headers, payload = _build_openai_payload(
        [
            {"role": "system", "content": "你是一个证明助手。"},
            {"role": "user", "content": "hello"},
        ],
        cfg,
    )

    assert url == "https://gateway.example.com/v1/chat/completions"
    assert headers["Authorization"] == "Bearer test-key"
    assert payload["messages"][0]["role"] == "developer"
    assert payload["messages"][1]["role"] == "user"


def test_openai_payload_keeps_system_role_by_default():
    cfg = LLMConfig(api_key="test-key", api_base="https://gateway.example.com/v1")

    url, _headers, payload = _build_openai_payload(
        [{"role": "system", "content": "system instruction"}],
        cfg,
    )

    assert url == "https://gateway.example.com/v1/chat/completions"
    assert payload["messages"][0]["role"] == "system"


def test_openai_payload_passes_tools_when_supplied():
    cfg = LLMConfig(api_key="test-key", api_base="https://gateway.example.com")

    _url, _headers, payload = _build_openai_payload(
        [{"role": "user", "content": "weather"}],
        cfg,
        tools=[
            {
                "type": "function",
                "function": {
                    "name": "get_current_weather",
                    "parameters": {"type": "object", "properties": {}},
                },
            }
        ],
    )

    assert payload["tool_choice"] == "auto"
    assert payload["tools"][0]["function"]["name"] == "get_current_weather"


def test_openai_payload_omits_optional_reasoning_fields_by_default():
    cfg = LLMConfig(api_key="test-key", api_base="https://gateway.example.com")

    _url, _headers, payload = _build_openai_payload(
        [{"role": "user", "content": "hello"}],
        cfg,
    )

    assert "reasoning_effort" not in payload
    assert "thinking" not in payload


def test_openai_payload_passes_deepseek_reasoning_extensions():
    cfg = LLMConfig(
        api_key="test-key",
        api_base="https://api.deepseek.com",
        model="deepseek-v4-pro",
        reasoning_effort="high",
        extra_body={"thinking": {"type": "enabled"}},
    )

    url, _headers, payload = _build_openai_payload(
        [{"role": "system", "content": "You are helpful"}],
        cfg,
    )

    assert url == "https://api.deepseek.com/v1/chat/completions"
    assert payload["model"] == "deepseek-v4-pro"
    assert payload["reasoning_effort"] == "high"
    assert payload["thinking"] == {"type": "enabled"}


def test_settings_expands_wondata_api_key_and_system_role(
    tmp_path: Path,
    monkeypatch,
):
    monkeypatch.setenv("WONDATA_API_KEY", "wondata-secret")
    cfg_path = tmp_path / "config.yaml"
    cfg_path.write_text(
        """
llm:
  api_key: "${WONDATA_API_KEY}"
  api_base: "https://gateway.example.com"
  api_format: "openai"
  model: "gpt-4.1"
  system_role: "developer"
""",
        encoding="utf-8",
    )

    llm_cfg = settings.get_llm_config(cfg_path)

    assert llm_cfg["api_key"] == "wondata-secret"
    assert llm_cfg["api_base"] == "https://gateway.example.com"
    assert llm_cfg["model"] == "gpt-4.1"
    assert llm_cfg["system_role"] == "developer"


def test_settings_loads_deepseek_reasoning_extensions(tmp_path: Path, monkeypatch):
    monkeypatch.setenv("DEEPSEEK_API_KEY", "deepseek-secret")
    cfg_path = tmp_path / "config.yaml"
    cfg_path.write_text(
        """
llm:
  api_key: "${DEEPSEEK_API_KEY}"
  api_base: "https://api.deepseek.com"
  api_format: "openai"
  model: "deepseek-v4-pro"
  reasoning_effort: "high"
  extra_body:
    thinking:
      type: "enabled"
  system_role: "system"
""",
        encoding="utf-8",
    )

    llm_cfg = settings.get_llm_config(cfg_path)

    assert llm_cfg["api_key"] == "deepseek-secret"
    assert llm_cfg["api_base"] == "https://api.deepseek.com"
    assert llm_cfg["model"] == "deepseek-v4-pro"
    assert llm_cfg["reasoning_effort"] == "high"
    assert llm_cfg["extra_body"] == {"thinking": {"type": "enabled"}}
    assert llm_cfg["system_role"] == "system"


def test_settings_uses_wondata_key_when_yaml_key_is_empty(tmp_path: Path, monkeypatch):
    monkeypatch.delenv("LLM_API_KEY", raising=False)
    monkeypatch.setenv("WONDATA_API_KEY", "wondata-secret")
    monkeypatch.delenv("DEEPSEEK_API_KEY", raising=False)
    cfg_path = tmp_path / "config.yaml"
    cfg_path.write_text(
        """
llm:
  api_key: ""
""",
        encoding="utf-8",
    )

    assert settings.get_llm_config(cfg_path)["api_key"] == "wondata-secret"


def test_settings_replaces_missing_env_reference_with_empty_string(
    tmp_path: Path,
    monkeypatch,
):
    monkeypatch.delenv("WONDATA_API_KEY", raising=False)
    monkeypatch.delenv("LLM_API_KEY", raising=False)
    monkeypatch.delenv("DEEPSEEK_API_KEY", raising=False)
    cfg_path = tmp_path / "config.yaml"
    cfg_path.write_text(
        """
llm:
  api_key: "${WONDATA_API_KEY}"
""",
        encoding="utf-8",
    )

    assert settings.get_llm_config(cfg_path)["api_key"] == ""


def test_settings_loads_local_config_override_next_to_selected_config(
    tmp_path: Path,
    monkeypatch,
):
    monkeypatch.delenv("LLM_API_KEY", raising=False)
    monkeypatch.delenv("WONDATA_API_KEY", raising=False)
    monkeypatch.delenv("DEEPSEEK_API_KEY", raising=False)
    cfg_path = tmp_path / "config.yaml"
    cfg_path.write_text(
        """
llm:
  api_key: ""
  api_base: "https://gateway.example.com"
  model: "gpt-4.1"
  system_role: "developer"
""",
        encoding="utf-8",
    )
    (tmp_path / "config.local.yaml").write_text(
        """
llm:
  api_key: "local-secret"
  model: "gpt-4.1-local"
""",
        encoding="utf-8",
    )

    llm_cfg = settings.get_llm_config(cfg_path)

    assert llm_cfg["api_key"] == "local-secret"
    assert llm_cfg["api_base"] == "https://gateway.example.com"
    assert llm_cfg["model"] == "gpt-4.1-local"
    assert llm_cfg["system_role"] == "developer"


def test_config_display_hides_credentials(tmp_path: Path, capsys, monkeypatch):
    from cli import _cmd_config

    cfg_path = tmp_path / "config.yaml"
    cfg_path.write_text("rocq_mcp:\n  env:\n    SERVICE_TOKEN: private-value\n")
    monkeypatch.setenv("PROVER_LLM_API_KEY", "sample-credential")
    _cmd_config(cfg_path)
    output = capsys.readouterr().out
    assert "llm.api_key = [redacted]" in output
    assert "rocq_mcp.env.SERVICE_TOKEN = [redacted]" in output
    assert "llm.api_key = sample" not in output
    assert "private-value" not in output
    assert "llm.model =" in output
    assert "sample-credential" not in repr(LLMConfig(api_key="sample-credential"))
