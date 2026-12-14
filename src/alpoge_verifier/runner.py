"""Google Antigravity SDK worker adapter + deterministic scripted backend for tests.

Every worker invocation creates a fresh, short-lived `Agent` session with:
- Tight `BudgetConfig` (prevents long-context degradation; StopReason triggers resets)
- Role-specific safety `policy` (read-only for blind reviewers; sandboxed workspace for explorers)
- Strict Pydantic `response_schema`
- Optional `@hooks.stop` gate and token usage aggregation
"""

from __future__ import annotations

import os
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Callable, Protocol, TypeVar

from pydantic import BaseModel

TModel = TypeVar("TModel", bound=BaseModel)


@dataclass
class WorkerBudget:
    """Operational and token limits enforced on every ephemeral worker."""

    max_model_calls: int = 12
    max_tool_calls: int = 30
    max_input_tokens: int = 80_000
    max_output_tokens: int = 16_000
    max_total_tokens: int = 96_000
    compaction_threshold: int | None = 45_000


@dataclass
class WorkerRunRequest:
    """Immutable specification for a single ephemeral agent worker call."""

    role: str  # "explorer" | "blind_reviewer" | "blank_slater" | "lit_scout"
    system_instructions: str
    prompt: str
    response_schema: type[BaseModel]
    workspace: Path
    read_only: bool = False
    allow_run_command: bool = False
    allow_web_search: bool = False
    denied_path_substrings: list[str] = field(default_factory=list)
    budget: WorkerBudget = field(default_factory=WorkerBudget)
    require_files_written: bool = False
    model: str | None = None
    metadata: dict[str, Any] = field(default_factory=dict)


@dataclass
class WorkerRunResult:
    """Result envelope returned by any backend."""

    parsed: BaseModel | None
    raw_text: str
    stop_reason: str = "UNSPECIFIED"
    prompt_tokens: int = 0
    candidate_tokens: int = 0
    thought_tokens: int = 0
    total_tokens: int = 0


class AgentBackend(Protocol):
    """Protocol implemented by both the live Antigravity SDK backend and test backends."""

    async def run_worker(self, req: WorkerRunRequest) -> WorkerRunResult: ...


class AntigravitySDKBackend:
    """Live backend powered by the Google Antigravity Python SDK (`google-antigravity`).

    Supports three execution modes:
    - `cloud` (default): Hosted Gemini / Vertex AI via `LocalAgentConfig`.
    - `litert`: Managed on-device execution via `LiteRTAgentConfig` (Metal/CUDA/NPU,
      zero API key required).
    - `local_openai`: External local OpenAI-compatible server (Ollama / LM Studio)
      via `LocalOpenAIAgentConfig(...).lightweight()` (zero API key required, keeps
      model weights hot in RAM across ephemeral worker resets).

    Follows SDK best practices:
    - Leaves `model` unset by default in cloud mode unless explicitly configured.
    - Enforces `policy.deny_all()` + explicit read-only allowlist for Blind Reviewers.
    - Enforces `policy.workspace_only()` + `RunCommandConfig(enable_sandbox=True)` for Explorers.
    - Applies `BudgetConfig` and `CompactionConfig` on every worker.
    """

    def __init__(
        self,
        *,
        mode: str = "cloud",  # "cloud" | "litert" | "local_openai"
        api_key: str | None = None,
        vertex: bool = False,
        project: str | None = None,
        location: str | None = None,
        default_model: str | None = None,
        reviewer_model: str | None = None,
        litert_model_path: str | None = None,
        litert_backend: str = "gpu",
        litert_cache_dir: Path | None = None,
        litert_speculative_decoding: bool = False,
        local_openai_base_url: str = "http://localhost:11434/v1",
        app_data_dir: Path | None = None,
    ) -> None:
        self.mode = mode
        self.api_key = api_key or os.environ.get("GEMINI_API_KEY")
        self.vertex = vertex
        self.project = project
        self.location = location
        self.default_model = default_model
        self.reviewer_model = reviewer_model
        self.litert_model_path = (
            os.path.expanduser(litert_model_path) if litert_model_path else None
        )
        self.litert_backend = litert_backend
        self.litert_cache_dir = (
            Path(os.path.expanduser(str(litert_cache_dir))).resolve()
            if litert_cache_dir
            else None
        )
        self.litert_speculative_decoding = litert_speculative_decoding
        self.local_openai_base_url = local_openai_base_url
        self.app_data_dir = app_data_dir

    @classmethod
    def litert(
        cls,
        *,
        model_path: str,
        backend: str = "gpu",
        cache_dir: Path | None = None,
        enable_speculative_decoding: bool = False,
        app_data_dir: Path | None = None,
    ) -> "AntigravitySDKBackend":
        """Convenience constructor for 100% on-device LiteRT execution (no API key)."""
        return cls(
            mode="litert",
            litert_model_path=model_path,
            litert_backend=backend,
            litert_cache_dir=cache_dir,
            litert_speculative_decoding=enable_speculative_decoding,
            app_data_dir=app_data_dir,
        )

    @classmethod
    def local_openai(
        cls,
        *,
        model: str,
        reviewer_model: str | None = None,
        base_url: str = "http://localhost:11434/v1",
        app_data_dir: Path | None = None,
    ) -> "AntigravitySDKBackend":
        """Convenience constructor for external local servers (Ollama / LM Studio)."""
        return cls(
            mode="local_openai",
            default_model=model,
            reviewer_model=reviewer_model,
            local_openai_base_url=base_url,
            app_data_dir=app_data_dir,
        )

    def build_sdk_config(self, req: WorkerRunRequest) -> Any:
        """Builds a configured Antigravity SDK config object for a single ephemeral worker."""
        try:
            from google.antigravity import (
                LiteRTAgentConfig,
                LocalAgentConfig,
                LocalOpenAIAgentConfig,
                types,
            )
            from google.antigravity.hooks import hooks, policy
        except ImportError as exc:
            raise RuntimeError(
                "The `google-antigravity` Python package is not installed. "
                "Install it with `uv sync` or `pip install google-antigravity`, "
                "and configure LiteRTAgentConfig / LocalOpenAIAgentConfig for on-device execution "
                "or GEMINI_API_KEY from https://aistudio.google.com/app/api-keys."
            ) from exc

        workspace_str = str(req.workspace.resolve())

        # 1. Build strict least-privilege policy stack
        policies: list[Any] = []
        if req.read_only:
            policies.extend(
                [
                    policy.deny_all(),
                    policy.allow("view_file"),
                    policy.allow("search_directory"),
                    policy.allow("find_file"),
                    policy.allow("list_directory"),
                ]
            )
            if req.allow_web_search:
                policies.extend(
                    [
                        policy.allow("search_web"),
                        policy.allow("read_url_content"),
                    ]
                )
        else:
            policies.append(policy.workspace_only([workspace_str]))
            if req.allow_run_command:
                policies.append(policy.allow_all())
            else:
                policies.append(policy.confirm_run_command())

        # Physical isolation predicates (e.g., sealed holdouts / grading controls)
        for blocked in req.denied_path_substrings:
            token = blocked
            policies.append(
                policy.deny(
                    "view_file",
                    when=lambda args, t=token: t in str(args),
                    name=f"deny_sealed_view_{token}",
                )
            )
            policies.append(
                policy.deny(
                    "run_command",
                    when=lambda args, t=token: t in str(args.get("CommandLine", "")),
                    name=f"deny_sealed_cmd_{token}",
                )
            )

        # 2. Capabilities + OS sandbox for run_command
        run_cmd_cfg = (
            types.RunCommandConfig(enable_sandbox=True)
            if req.allow_run_command and not req.read_only
            else None
        )
        capabilities = types.CapabilitiesConfig(
            agent_behavior=types.AgentBehavior.AUTONOMOUS,
            enable_subagents=False,  # Workers are atomic & strictly budgeted
            run_command_config=run_cmd_cfg,
        )

        # 3. Tight BudgetConfig & CompactionConfig
        budget_cfg = types.BudgetConfig(
            max_model_calls=req.budget.max_model_calls,
            max_tool_calls=req.budget.max_tool_calls,
            max_input_tokens=req.budget.max_input_tokens,
            max_output_tokens=req.budget.max_output_tokens,
            max_total_tokens=req.budget.max_total_tokens,
        )
        compaction_cfg = (
            types.CompactionConfig(token_threshold=req.budget.compaction_threshold)
            if req.budget.compaction_threshold is not None
            else None
        )

        # 4. Optional stop hook ensuring explorers actually wrote files if claiming survival
        agent_hooks: list[Any] = []
        if req.require_files_written:
            workspace_path = req.workspace.resolve()

            @hooks.stop
            async def ensure_artifact_present(data: Any) -> Any:
                has_files = any(p.is_file() for p in workspace_path.rglob("*"))
                if (
                    not has_files
                    and getattr(data, "continuation_count", 0) == 0
                    and "survived_exploration" in getattr(data, "response_text", "")
                ):
                    return types.StopHookResult(
                        decision=types.StopDecision.CONTINUE,
                        reason=(
                            "You claimed 'survived_exploration' without creating any "
                            "artifact file in your workspace. Either write the formal "
                            "artifact or report an honest null/stalled status."
                        ),
                    )
                return types.StopHookResult(decision=types.StopDecision.ALLOW_STOP)

            agent_hooks.append(ensure_artifact_present)

        # Mode A: On-device LiteRT (all roles if mode == "litert", or cross-family reviewer)
        if self.mode == "litert" or (req.role == "blind_reviewer" and self.litert_model_path):
            if not self.litert_model_path:
                raise ValueError("litert_model_path is required when mode='litert'.")
            litert_compaction = (
                types.CompactionConfig(
                    token_threshold=min(req.budget.compaction_threshold, 40_960)
                )
                if req.budget.compaction_threshold is not None
                else None
            )
            litert_kwargs: dict[str, Any] = {
                "model_path": self.litert_model_path,
                "backend": self.litert_backend,
                "enable_speculative_decoding": self.litert_speculative_decoding,
                "system_instructions": req.system_instructions,
                "response_schema": req.response_schema,
                "workspaces": [workspace_str],
                "policies": policies,
                "budget_config": budget_cfg,
                "hooks": agent_hooks,
            }
            if litert_compaction is not None:
                litert_kwargs["compaction_config"] = litert_compaction
            if self.litert_cache_dir is not None:
                litert_kwargs["cache_dir"] = str(self.litert_cache_dir)
            if self.app_data_dir is not None:
                litert_kwargs["app_data_dir"] = str(self.app_data_dir.resolve())
            return LiteRTAgentConfig(**litert_kwargs)

        selected_model = req.model
        if selected_model is None:
            selected_model = (
                self.reviewer_model
                if req.role == "blind_reviewer" and self.reviewer_model
                else self.default_model
            )

        # Mode B: Local OpenAI-compatible server (Ollama / LM Studio)
        if self.mode == "local_openai":
            if not selected_model:
                raise ValueError("default_model is required when mode='local_openai'.")
            openai_kwargs: dict[str, Any] = {
                "model": selected_model,
                "base_url": self.local_openai_base_url,
                "system_instructions": req.system_instructions,
                "response_schema": req.response_schema,
                "workspaces": [workspace_str],
                "policies": policies,
                "budget_config": budget_cfg,
                "hooks": agent_hooks,
            }
            if compaction_cfg is not None:
                openai_kwargs["compaction_config"] = compaction_cfg
            if self.app_data_dir is not None:
                openai_kwargs["app_data_dir"] = str(self.app_data_dir.resolve())
            return LocalOpenAIAgentConfig(**openai_kwargs).lightweight()

        # Mode C: Hosted Gemini / Vertex AI
        kwargs: dict[str, Any] = {
            "system_instructions": req.system_instructions,
            "response_schema": req.response_schema,
            "workspaces": [workspace_str],
            "capabilities": capabilities,
            "policies": policies,
            "budget_config": budget_cfg,
            "hooks": agent_hooks,
        }
        if compaction_cfg is not None:
            kwargs["compaction_config"] = compaction_cfg
        if selected_model is not None:
            kwargs["model"] = selected_model
        if self.app_data_dir is not None:
            kwargs["app_data_dir"] = str(self.app_data_dir.resolve())
        if self.vertex:
            kwargs["vertex"] = True
            if self.api_key:
                kwargs["api_key"] = self.api_key
            if self.project:
                kwargs["project"] = self.project
            if self.location:
                kwargs["location"] = self.location
        elif self.api_key:
            kwargs["api_key"] = self.api_key

        return LocalAgentConfig(**kwargs)

    async def run_worker(self, req: WorkerRunRequest) -> WorkerRunResult:
        from google.antigravity import Agent

        req.workspace.mkdir(parents=True, exist_ok=True)
        config = self.build_sdk_config(req)

        async with Agent(config=config) as agent:
            response = await agent.chat(req.prompt)
            raw_text = await response.text()
            structured = await response.structured_output()
            parsed = (
                req.response_schema.model_validate(structured)
                if structured is not None
                else None
            )

            stop_reason_obj = getattr(response, "stop_reason", None)
            stop_reason = (
                getattr(stop_reason_obj, "name", str(stop_reason_obj))
                if stop_reason_obj is not None
                else "UNSPECIFIED"
            )

            usage = getattr(agent.conversation, "total_usage", None)
            return WorkerRunResult(
                parsed=parsed,
                raw_text=raw_text,
                stop_reason=stop_reason,
                prompt_tokens=int(getattr(usage, "prompt_token_count", 0) or 0),
                candidate_tokens=int(getattr(usage, "candidates_token_count", 0) or 0),
                thought_tokens=int(getattr(usage, "thoughts_token_count", 0) or 0),
                total_tokens=int(getattr(usage, "total_token_count", 0) or 0),
            )


ScriptedHandler = Callable[[WorkerRunRequest], WorkerRunResult]


class MockScriptedBackend:
    """Deterministic backend for tests and offline verification demos.

    Records every `WorkerRunRequest` verbatim so tests can assert strict
    information barriers (e.g., Blind Reviewers NEVER receive claimant CoT,
    Blank Slaters NEVER receive claimant proof artifacts).
    """

    def __init__(self, handler: ScriptedHandler) -> None:
        self._handler = handler
        self.recorded_requests: list[WorkerRunRequest] = []

    async def run_worker(self, req: WorkerRunRequest) -> WorkerRunResult:
        req.workspace.mkdir(parents=True, exist_ok=True)
        self.recorded_requests.append(req)
        return self._handler(req)
