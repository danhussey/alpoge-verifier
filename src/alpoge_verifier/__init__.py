"""Alpöge-style epistemic verification harness on the Google Antigravity SDK."""

from .kernel import EpistemicKernel, KernelConfig
from .ledger import ClaimLedger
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

__all__ = [
    "AgentBackend",
    "AntigravitySDKBackend",
    "BlankSlateResult",
    "CertifiedClaimCard",
    "ClaimLedger",
    "ClaimSpec",
    "ControlCheckResult",
    "ControlObject",
    "EpistemicKernel",
    "EpistemicStatus",
    "ExplorerReport",
    "FailureModeSpec",
    "FailureModeVerdict",
    "HumanHandoverDossier",
    "KernelConfig",
    "MockScriptedBackend",
    "OracleReport",
    "PriorArtDossier",
    "PriorArtEntry",
    "SidewaysDiscovery",
]
