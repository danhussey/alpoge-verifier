"""Alpöge-style epistemic verification harness on the Google Antigravity SDK."""

from .benchmark import StepBackBenchmark, StepBackTask, default_lean4_calibration_ladder
from .kernel import EpistemicKernel, KernelConfig
from .ledger import ClaimLedger
from .memory_bank import CertifiedMemoryBank
from .runner import AntigravitySDKBackend, AgentBackend, MockScriptedBackend
from .schemas import (
    BlankSlateResult,
    CertifiedClaimCard,
    ClaimSpec,
    ControlCheckResult,
    ControlObject,
    EpistemicStatus,
    ExplorerReport,
    FailureModeSpec,
    FailureModeVerdict,
    HumanHandoverDossier,
    OracleReport,
    PriorArtDossier,
    PriorArtEntry,
    SidewaysDiscovery,
)
from .telemetry import BenchmarkAnalyzer, FailureRegime, PairedComparison, TrialRecord

__all__ = [
    "AgentBackend",
    "AntigravitySDKBackend",
    "BenchmarkAnalyzer",
    "BlankSlateResult",
    "CertifiedClaimCard",
    "CertifiedMemoryBank",
    "ClaimLedger",
    "ClaimSpec",
    "ControlCheckResult",
    "ControlObject",
    "EpistemicKernel",
    "EpistemicStatus",
    "ExplorerReport",
    "FailureModeSpec",
    "FailureModeVerdict",
    "FailureRegime",
    "HumanHandoverDossier",
    "KernelConfig",
    "MockScriptedBackend",
    "OracleReport",
    "PairedComparison",
    "PriorArtDossier",
    "PriorArtEntry",
    "SidewaysDiscovery",
    "StepBackBenchmark",
    "StepBackTask",
    "TrialRecord",
    "default_lean4_calibration_ladder",
]
