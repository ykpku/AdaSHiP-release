"""
LLM chat-completion client supporting OpenAI and Claude-style APIs.

Merged with verify-agent's llm_client: when ``api_format == "claude"`` and
``tools`` are provided, they're passed through natively and any ``tool_use``
blocks in the response are rewritten to ``\u0060\u0060\u0060tool_call`` JSON fences so the
unified ``extract_tool_calls`` parser stays format-agnostic.
"""
from __future__ import annotations

import json
import logging
import time
from dataclasses import dataclass, field
from typing import Any, Optional

import requests

log = logging.getLogger(__name__)


@dataclass
class LLMConfig:
    api_key: str = field(repr=False)
    api_base: str = "https://api.openai.com/v1"
    model: str = "gpt-4o"
    # None means "do not send the parameter at all" — some providers/models
    # (e.g. claude-haiku via OpenAI-compatible gateways) reject `temperature`
    # with HTTP 400 "`temperature` is deprecated for this model".
    temperature: float | None = None
    max_tokens: int = 4096
    timeout: int = 120
    max_retries: int = 3
    api_format: str = "openai"
    thinking: dict = field(default_factory=dict)
    # Optional OpenAI-compatible extensions. They are only emitted when
    # configured, so providers that do not support them keep the previous
    # request shape.
    reasoning_effort: str = ""
    extra_body: dict = field(default_factory=dict)
    # OpenAI-compatible providers differ on whether the instruction role is
    # named "system" or "developer". Agent code always emits "system"; the
    # client rewrites that role here when a provider prefers "developer".
    system_role: str = "system"


@dataclass
class LLMResponse:
    content: str
    model: str
    prompt_tokens: int
    completion_tokens: int
    elapsed_sec: float
    raw: Optional[dict] = None


def _normalise_openai_messages(messages: list[dict], cfg: LLMConfig) -> list[dict]:
    """Return messages with the configured instruction role applied."""

    system_role = (cfg.system_role or "system").strip().lower()
    if system_role not in {"system", "developer"}:
        system_role = "system"
    if system_role == "system":
        return messages
    normalised: list[dict] = []
    for msg in messages:
        if msg.get("role") == "system":
            updated = dict(msg)
            updated["role"] = system_role
            normalised.append(updated)
        else:
            normalised.append(msg)
    return normalised


def _build_openai_payload(
    messages: list[dict],
    cfg: LLMConfig,
    *,
    tools: Optional[list[dict]] = None,
) -> tuple[str, dict, dict]:
    base = cfg.api_base.rstrip("/")
    if not base.endswith("/v1"):
        base = f"{base}/v1"
    url = f"{base}/chat/completions"
    headers = {
        "Content-Type": "application/json",
        "Authorization": f"Bearer {cfg.api_key}",
    }
    payload: dict[str, Any] = {
        "model": cfg.model,
        "messages": _normalise_openai_messages(messages, cfg),
        "max_tokens": cfg.max_tokens,
    }
    if cfg.temperature is not None:
        payload["temperature"] = cfg.temperature
    if cfg.extra_body:
        payload.update(dict(cfg.extra_body))
    if cfg.reasoning_effort:
        payload["reasoning_effort"] = cfg.reasoning_effort
    if tools:
        payload["tools"] = tools
        payload["tool_choice"] = "auto"
    return url, headers, payload


def _build_claude_payload(
    messages: list[dict],
    cfg: LLMConfig,
    *,
    tools: Optional[list[dict]] = None,
) -> tuple[str, dict, dict]:
    url = f"{cfg.api_base.rstrip('/')}/v1/messages"
    headers = {
        "Content-Type": "application/json",
        "Authorization": f"Bearer {cfg.api_key}",
        "Accept": "application/json",
    }

    system_text = ""
    user_messages: list[dict] = []
    for m in messages:
        if m["role"] == "system":
            system_text += m["content"] + "\n"
        else:
            role = m["role"] if m["role"] in {"user", "assistant"} else "user"
            user_messages.append({"role": role, "content": m["content"]})

    payload: dict[str, Any] = {
        "model": cfg.model,
        "system": system_text.strip(),
        "messages": user_messages,
        "max_tokens": cfg.max_tokens,
    }
    if cfg.thinking:
        payload["thinking"] = cfg.thinking
    if tools:
        payload["tools"] = tools
        payload["tool_choice"] = {"type": "auto"}
    return url, headers, payload


def _parse_openai_response(body: dict, cfg: LLMConfig, elapsed: float) -> LLMResponse:
    choice = body["choices"][0]
    usage = body.get("usage", {})
    return LLMResponse(
        content=choice["message"]["content"] or "",
        model=body.get("model", cfg.model),
        prompt_tokens=usage.get("prompt_tokens", 0),
        completion_tokens=usage.get("completion_tokens", 0),
        elapsed_sec=round(elapsed, 2),
        raw=body,
    )


def _parse_claude_response(body: dict, cfg: LLMConfig, elapsed: float) -> LLMResponse:
    """Flatten Claude messages API response into a unified text stream.

    Native ``tool_use`` blocks are serialised back to ``\u0060\u0060\u0060tool_call`` JSON so
    the rest of the agent doesn't need to special-case them.
    """
    pieces: list[str] = []
    for p in body.get("content", []):
        ptype = p.get("type")
        if ptype == "text":
            pieces.append(p.get("text", ""))
        elif ptype == "tool_use":
            payload = {
                "name": p.get("name", ""),
                "arguments": p.get("input", {}) or {},
            }
            pieces.append(
                "\n```tool_call\n"
                + json.dumps(payload, ensure_ascii=False)
                + "\n```\n"
            )
        elif ptype == "thinking":
            t = p.get("thinking") or p.get("text") or ""
            if t:
                pieces.append(t)
    usage = body.get("usage", {})
    return LLMResponse(
        content="".join(pieces),
        model=body.get("model", cfg.model),
        prompt_tokens=usage.get("input_tokens", 0),
        completion_tokens=usage.get("output_tokens", 0),
        elapsed_sec=round(elapsed, 2),
        raw=body,
    )


def chat_completion(
    messages: list[dict],
    cfg: LLMConfig,
    *,
    tools: Optional[list[dict]] = None,
) -> LLMResponse:
    """Send a chat-completion request and return the parsed response."""
    if cfg.api_format == "claude":
        url, headers, payload = _build_claude_payload(messages, cfg, tools=tools)
        parse_fn = _parse_claude_response
    else:
        url, headers, payload = _build_openai_payload(messages, cfg, tools=tools)
        parse_fn = _parse_openai_response

    log.debug("LLM request: %s  model=%s", url, cfg.model)

    last_err: Optional[Exception] = None
    for attempt in range(1, cfg.max_retries + 1):
        t0 = time.time()
        try:
            resp = requests.post(url, headers=headers, json=payload, timeout=cfg.timeout)
            elapsed = time.time() - t0

            if resp.status_code == 429:
                retry_after_hdr = resp.headers.get("Retry-After", "")
                try:
                    retry_after = int(retry_after_hdr) if retry_after_hdr else 0
                except ValueError:
                    retry_after = 0
                wait = max(retry_after, min(2 ** attempt, 60))
                body_preview = (resp.text or "")[:300]
                log.warning(
                    "Rate-limited (429) by %s (attempt %d/%d), retrying in %ds … body=%s",
                    url, attempt, cfg.max_retries, wait, body_preview,
                )
                last_err = RuntimeError(
                    f"HTTP 429 rate-limited by {url}: {body_preview}"
                )
                time.sleep(wait)
                continue

            if resp.status_code >= 400:
                body_preview = resp.text[:500]
                log.error("HTTP %d from %s (attempt %d/%d): %s",
                          resp.status_code, url, attempt, cfg.max_retries, body_preview)
                last_err = RuntimeError(f"HTTP {resp.status_code}: {body_preview}")
                time.sleep(min(2 ** attempt, 30))
                continue

            raw_text = resp.text
            if not raw_text.strip():
                last_err = RuntimeError(f"Empty response from {url}")
                time.sleep(min(2 ** attempt, 30))
                continue

            try:
                body = resp.json()
            except json.JSONDecodeError as je:
                body_preview = raw_text[:500]
                err = RuntimeError(
                    f"Non-JSON response from {url}: {body_preview}"
                )
                err.__cause__ = je
                last_err = err
                time.sleep(min(2 ** attempt, 30))
                continue

            return parse_fn(body, cfg, elapsed)

        except requests.exceptions.Timeout:
            log.warning("Request timed out (attempt %d/%d)", attempt, cfg.max_retries)
            last_err = TimeoutError(f"LLM request timed out after {cfg.timeout}s")
        except requests.exceptions.ConnectionError as exc:
            last_err = exc
            time.sleep(min(2 ** attempt, 30))
        except requests.exceptions.RequestException as exc:
            last_err = exc
            time.sleep(min(2 ** attempt, 30))

    raise RuntimeError(
        f"LLM request failed after {cfg.max_retries} attempts: {last_err}"
    ) from last_err


# Back-compat alias — verify-agent uses ``chat`` as the public entry point.
chat = chat_completion
