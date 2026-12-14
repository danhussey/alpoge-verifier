"""Tests verifying AntigravitySDKBackend configuration & policy wiring."""

from __future__ import annotations

import sys
import types as pytypes
from pathlib import Path

from alpoge_verifier.runner import AntigravitySDKBackend, WorkerBudget, WorkerRunRequest
from alpoge_verifier.schemas import FailureModeVerdict


def _install_fake_antigravity_sdk(monkeypatch):
    """Installs a lightweight stub of google.antigravity to test config wiring offline."""
    captured: dict = {}

    class FakeObj:
        def __init__(self, **kwargs):
            self.kwargs = kwargs

    class FakeBuiltinEnum:
        AUTONOMOUS = "AUTONOMOUS"
        CONTINUE = "CONTINUE"
        ALLOW_STOP = "ALLOW_STOP"

    ag_types = pytypes.SimpleNamespace(
        AgentBehavior=FakeBuiltinEnum,
        StopDecision=FakeBuiltinEnum,
        RunCommandConfig=lambda **kw: ("RunCommandConfig", kw),
        CapabilitiesConfig=lambda **kw: ("CapabilitiesConfig", kw),
        BudgetConfig=lambda **kw: ("BudgetConfig", kw),
        CompactionConfig=lambda **kw: ("CompactionConfig", kw),
        StopHookResult=lambda **kw: ("StopHookResult", kw),
    )

    policy_mod = pytypes.SimpleNamespace(
        deny_all=lambda: ("deny_all",),
        allow_all=lambda: ("allow_all",),
        confirm_run_command=lambda: ("confirm_run_command",),
        workspace_only=lambda ws: ("workspace_only", ws),
        allow=lambda tool, **kw: ("allow", tool, kw),
        deny=lambda tool, **kw: ("deny", tool, kw),
    )
    hooks_mod = pytypes.SimpleNamespace(stop=lambda fn: fn)

    def local_cfg(**kwargs):
        captured["local"] = kwargs
        return FakeObj(**kwargs)

    def litert_cfg(**kwargs):
        captured["litert"] = kwargs
        return FakeObj(**kwargs)

    class FakeOpenAICfg(FakeObj):
        def lightweight(self):
            return self

    def local_openai_cfg(**kwargs):
        captured["local_openai"] = kwargs
        return FakeOpenAICfg(**kwargs)

    ag_pkg = pytypes.ModuleType("google.antigravity")
    ag_pkg.LocalAgentConfig = local_cfg  # type: ignore[attr-defined]
    ag_pkg.LiteRTAgentConfig = litert_cfg  # type: ignore[attr-defined]
    ag_pkg.LocalOpenAIAgentConfig = local_openai_cfg  # type: ignore[attr-defined]
    ag_pkg.types = ag_types  # type: ignore[attr-defined]

    ag_hooks_pkg = pytypes.ModuleType("google.antigravity.hooks")
    ag_hooks_pkg.policy = policy_mod  # type: ignore[attr-defined]
    ag_hooks_pkg.hooks = hooks_mod  # type: ignore[attr-defined]

    google_pkg = pytypes.ModuleType("google")
    google_pkg.antigravity = ag_pkg  # type: ignore[attr-defined]

    monkeypatch.setitem(sys.modules, "google", google_pkg)
    monkeypatch.setitem(sys.modules, "google.antigravity", ag_pkg)
    monkeypatch.setitem(sys.modules, "google.antigravity.hooks", ag_hooks_pkg)
    return captured


def test_sdk_backend_enforces_read_only_policy_and_budgets_for_blind_reviewers(
    monkeypatch, tmp_path: Path
) -> None:
    captured = _install_fake_antigravity_sdk(monkeypatch)
    backend = AntigravitySDKBackend(api_key="test-key")

    req = WorkerRunRequest(
        role="blind_reviewer",
        system_instructions="Be blind and adversarial.",
        prompt="Audit FM1",
        response_schema=FailureModeVerdict,
        workspace=tmp_path,
        read_only=True,
        allow_run_command=False,
        budget=WorkerBudget(max_model_calls=5, max_total_tokens=32_000),
    )
    backend.build_sdk_config(req)

    cfg = captured["local"]
    assert "model" not in cfg  # SDK default preserved when unset
    assert cfg["response_schema"] is FailureModeVerdict
    assert ("deny_all",) in cfg["policies"]
    assert ("allow", "view_file", {}) in cfg["policies"]
    assert ("allow_all",) not in cfg["policies"]
    assert cfg["budget_config"] == (
        "BudgetConfig",
        {
            "max_model_calls": 5,
            "max_tool_calls": 30,
            "max_input_tokens": 80_000,
            "max_output_tokens": 16_000,
            "max_total_tokens": 32_000,
        },
    )


def test_sdk_backend_enables_sandbox_and_sealed_predicates_for_explorers(
    monkeypatch, tmp_path: Path
) -> None:
    captured = _install_fake_antigravity_sdk(monkeypatch)
    backend = AntigravitySDKBackend(api_key="test-key")

    req = WorkerRunRequest(
        role="explorer",
        system_instructions="Explore.",
        prompt="Prove theorem.",
        response_schema=FailureModeVerdict,
        workspace=tmp_path,
        read_only=False,
        allow_run_command=True,
        denied_path_substrings=["sealed_controls"],
        require_files_written=True,
    )
    backend.build_sdk_config(req)

    cfg = captured["local"]
    assert cfg["capabilities"][1]["run_command_config"] == (
        "RunCommandConfig",
        {"enable_sandbox": True},
    )
    assert len(cfg["hooks"]) == 1
    deny_policies = [p for p in cfg["policies"] if p[0] == "deny"]
    assert len(deny_policies) == 2  # view_file + run_command sealed predicates


def test_real_google_antigravity_sdk_config_validates_for_explorer_and_reviewer(
    tmp_path: Path,
) -> None:
    """Validates build_sdk_config directly against the REAL installed google-antigravity SDK."""
    from google.antigravity import LocalAgentConfig

    backend = AntigravitySDKBackend(api_key="dummy-key-for-config-validation")

    reviewer_req = WorkerRunRequest(
        role="blind_reviewer",
        system_instructions="Blind adversarial reviewer.",
        prompt="Audit FM1",
        response_schema=FailureModeVerdict,
        workspace=tmp_path,
        read_only=True,
        allow_run_command=False,
        budget=WorkerBudget(max_model_calls=4, max_total_tokens=30_000),
    )
    reviewer_cfg = backend.build_sdk_config(reviewer_req)
    assert isinstance(reviewer_cfg, LocalAgentConfig)
    assert "FailureModeVerdict" in str(reviewer_cfg.response_schema)
    assert reviewer_cfg.budget_config.max_model_calls == 4
    assert reviewer_cfg.budget_config.max_total_tokens == 30_000

    explorer_req = WorkerRunRequest(
        role="explorer",
        system_instructions="Exploratory prover.",
        prompt="Prove theorem.",
        response_schema=FailureModeVerdict,
        workspace=tmp_path,
        read_only=False,
        allow_run_command=True,
        denied_path_substrings=["sealed_controls"],
        require_files_written=True,
        budget=WorkerBudget(max_model_calls=8, max_total_tokens=64_000),
    )
    explorer_cfg = backend.build_sdk_config(explorer_req)
    assert isinstance(explorer_cfg, LocalAgentConfig)
    assert explorer_cfg.capabilities.run_command_config.enable_sandbox is True
    assert len(explorer_cfg.hooks) == 1


def test_real_google_antigravity_on_device_litert_and_local_openai_configs(
    tmp_path: Path,
) -> None:
    """Validates on-device LiteRTAgentConfig and LocalOpenAIAgentConfig against real SDK."""
    from google.antigravity import LiteRTAgentConfig, LocalOpenAIAgentConfig

    fake_model = tmp_path / "model.litertlm"
    fake_model.write_bytes(b"placeholder")

    litert_backend = AntigravitySDKBackend.litert(
        model_path=str(fake_model),
        backend="gpu",
        cache_dir=tmp_path / "metal_cache",
        enable_speculative_decoding=True,
    )
    req = WorkerRunRequest(
        role="explorer",
        system_instructions="On-device Lean prover.",
        prompt="Prove lemma.",
        response_schema=FailureModeVerdict,
        workspace=tmp_path,
        read_only=False,
        allow_run_command=True,
        budget=WorkerBudget(max_model_calls=6, max_total_tokens=40_000, compaction_threshold=50_000),
    )
    litert_cfg = litert_backend.build_sdk_config(req)
    assert isinstance(litert_cfg, LiteRTAgentConfig)
    assert litert_cfg.model_path == str(fake_model)
    assert litert_cfg.enable_speculative_decoding is True
    # Clamped safely to LiteRT 64k KV-cache ceiling (40,960)
    assert litert_cfg.compaction_config.token_threshold <= 40_960

    openai_backend = AntigravitySDKBackend.local_openai(
        model="gemma4:e4b",
        base_url="http://localhost:11434/v1",
    )
    openai_cfg = openai_backend.build_sdk_config(req)
    assert isinstance(openai_cfg, LocalOpenAIAgentConfig)
    assert openai_cfg.model == "gemma4:e4b"
    assert openai_cfg.base_url == "http://localhost:11434/v1"


