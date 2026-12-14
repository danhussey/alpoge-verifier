"""Strict Pydantic schemas implementing the Alpöge epistemic contract.

Every boundary crossing between an untrusted LLM worker and the deterministic
Epistemic Kernel is validated against one of these schemas.
"""

from __future__ import annotations

from datetime import datetime, timezone
from enum import Enum
from typing import Any, Literal

from pydantic import BaseModel, Field


def _utc_now() -> datetime:
    return datetime.now(timezone.utc)


class EpistemicStatus(str, Enum):
    """Lifecycle status of a research branch or candidate claim."""

    NULL_RESULT = "null_result"
    KILLED_BY_CONTROL = "killed_by_control"
    VACUOUS = "vacuous"
    STALLED = "stalled"
    BUDGET_EXHAUSTED = "budget_exhausted"
    SURVIVED_EXPLORATION = "survived_exploration"
    ORACLE_FAILED = "oracle_failed"
    ORACLE_PASSED = "oracle_passed"
    REJECTED_BY_CRITIC = "rejected_by_critic"
    BLANK_SLATE_FAILED = "blank_slate_failed"
    CERTIFIED = "certified"
    HANDED_OVER = "handed_over"


class ControlRole(str, Enum):
    """Whether a control object should fail (negative/barrier) or pass (sanity)."""

    NEGATIVE_COUNTEREXAMPLE = "negative_counterexample"
    POSITIVE_SANITY = "positive_sanity"


class ControlObject(BaseModel):
    """A shared control object given to every concurrent explorer.

    In Alpöge's workflow, negative controls are objects where the target claim
    is known to be FALSE (or tight). Any method that 'proves' the claim on a
    negative control over-certifies and is killed immediately.
    """

    control_id: str = Field(description="Unique identifier for this control object.")
    name: str = Field(description="Human-readable name (e.g., 'Davenport-Heilbronn L-function').")
    role: ControlRole = ControlRole.NEGATIVE_COUNTEREXAMPLE
    description: str = Field(description="Why this control discriminates valid from invalid methods.")
    specification: str = Field(
        description="Formal code/SMT/Lean snippet or executable assertion for the oracle."
    )
    expected_outcome: Literal["must_fail_to_certify", "must_certify"] = "must_fail_to_certify"


class ControlCheckResult(BaseModel):
    """Machine-checked or self-reported behavior on a single control object."""

    control_id: str
    passed_discrimination: bool = Field(
        description=(
            "True iff the method respected the control (i.e. failed to prove a "
            "negative counterexample, or succeeded on a positive sanity control)."
        )
    )
    observed: str = Field(description="Observed outcome or counterexample witness.")


class PriorArtEntry(BaseModel):
    """A grounded reference verified against an external literature/library source."""

    identifier: str = Field(description="DOI, arXiv ID, Mathlib declaration, or canonical citation key.")
    title: str
    key_result: str = Field(description="Exact statement/bound/technique relevant to the goal.")
    known_obstruction: str | None = Field(
        default=None,
        description="Known barrier, counterexample, or dead end reported in this reference.",
    )
    verified_source: bool = Field(
        default=False,
        description="Whether an automated lookup confirmed the identifier exists.",
    )


class PriorArtDossier(BaseModel):
    """Compact, grounded prior-art packet so workers launch off current knowledge."""

    goal: str
    entries: list[PriorArtEntry] = Field(default_factory=list)
    canonical_definitions: list[str] = Field(
        default_factory=list,
        description="Exact formal definitions/conventions from literature to prevent spec drift.",
    )
    known_barriers: list[str] = Field(
        default_factory=list,
        description="Known impossibility results, barriers, or common proof pitfalls.",
    )


class ClaimSpec(BaseModel):
    """A concrete, falsifiable claim produced by an explorer or sideways pivot."""

    claim_id: str
    title: str
    formal_statement: str = Field(
        description="Exact formal statement (Lean theorem signature, SMT formula, or formal spec)."
    )
    informal_statement: str = Field(
        description="Clear mathematical/scientific summary of what is claimed."
    )
    assumptions: list[str] = Field(
        default_factory=list,
        description="Every explicit hypothesis/precondition required for the claim.",
    )
    artifact_files: list[str] = Field(
        default_factory=list,
        description="Relative file paths inside the worker workspace containing the proof/code.",
    )
    origin: Literal["primary", "sideways_dual", "decomposition"] = "primary"
    parent_claim_id: str | None = None


class SidewaysDiscovery(BaseModel):
    """A non-vacuous dual, obstruction, or adjacent result noticed along a stalled branch."""

    claim: ClaimSpec
    why_discovered_sideways: str = Field(
        description="How investigating the original goal exposed this non-vacuous dual/result."
    )
    preliminary_control_separation: str = Field(
        description="Why this sideways claim appears to separate from the shared control objects."
    )


class ExplorerReport(BaseModel):
    """Structured report returned by each seeded parallel Explorer.

    Notice: reporting NULL_RESULT or KILLED_BY_CONTROL is explicitly valid and
    rewarded. Every explorer MUST identify its `first_unjustified_step`.
    """

    seed_id: str
    seed_strategy: str
    status: Literal[
        "survived_exploration",
        "killed_by_control",
        "vacuous",
        "null_result",
        "stalled",
    ]
    first_unjustified_step: str = Field(
        description=(
            "The first step in the argument that is not yet fully machine-justified, "
            "or 'NONE (fully verified by local oracle)' if none remains."
        )
    )
    control_observations: list[ControlCheckResult] = Field(default_factory=list)
    candidate_claim: ClaimSpec | None = None
    sideways_discoveries: list[SidewaysDiscovery] = Field(default_factory=list)
    dead_end_signature: str | None = Field(
        default=None,
        description="Compact 1-2 sentence summary of why this branch died, if it died.",
    )
    # Kept strictly internal to audit logs; NEVER passed to blind reviewers!
    internal_notes: str = Field(
        default="",
        description="Explorer's private scratch notes. Stripped before review.",
    )


class OracleReport(BaseModel):
    """Deterministic, non-LLM verification receipt."""

    oracle_name: str
    passed: bool
    target_verified: bool
    controls_separated: bool
    control_results: list[ControlCheckResult] = Field(default_factory=list)
    spec_integrity_ok: bool = True
    axioms_used: list[str] = Field(default_factory=list)
    forbidden_constructs: list[str] = Field(default_factory=list)
    receipt_hash: str = Field(description="SHA-256 digest of verified artifact files + command output.")
    stdout_excerpt: str = ""
    stderr_excerpt: str = ""
    diagnostics: list[str] = Field(default_factory=list)


class FailureModeSpec(BaseModel):
    """A single sharp failure mode assigned to one blind sniper reviewer."""

    mode_id: str
    name: str
    description: str
    audit_checklist: list[str]


class Objection(BaseModel):
    """A concrete, falsifiable objection raised by a blind reviewer."""

    mode_id: str
    severity: Literal["fatal", "major", "minor", "human_irreducible"]
    location: str = Field(description="File/line, lemma name, or assumption index.")
    summary: str
    falsification_test: str = Field(
        description="Concrete check or counterexample demonstrating the flaw."
    )


class FailureModeVerdict(BaseModel):
    """Verdict returned by a single blind failure-mode sniper reviewer."""

    mode_id: str
    reviewer_pass: int = 1
    decision: Literal["CLEAR", "OBJECTION", "UNCERTAIN_NEEDS_HUMAN"]
    objections: list[Objection] = Field(default_factory=list)
    residual_uncertainty: str = Field(
        default="",
        description="Uncertainty remaining on this failure mode that only a human expert can resolve.",
    )


class BlankSlateResult(BaseModel):
    """Outcome of statement-only independent re-derivation by a fresh Blank Slater."""

    claim_id: str
    succeeded: bool
    oracle_report: OracleReport | None = None
    repro_strategy_summary: str = ""
    divergences_from_spec: list[str] = Field(default_factory=list)
    stop_reason: str = "UNSPECIFIED"


class CertifiedClaimCard(BaseModel):
    """Compressed, verified interface card allowed into the Executive's precious context.

    Higher-tier contexts load ONLY these cards—never raw compiler logs, failed
    proof branches, or unverified worker prose.
    """

    claim_id: str
    title: str
    origin: Literal["primary", "sideways_dual", "decomposition"]
    formal_statement: str
    informal_statement: str
    assumptions: list[str]
    oracle_name: str
    receipt_hash: str
    cleared_failure_modes: list[str]
    blank_slate_reproved: bool
    artifact_snapshot_dir: str
    interface_summary: str = Field(
        description="<= 1 paragraph summary of how downstream claims may use this result."
    )
    certified_at: datetime = Field(default_factory=_utc_now)


class SaturationSnapshot(BaseModel):
    """Information-gain tracking across independent review passes."""

    pass_index: int
    total_objections_raised: int
    novel_objections_raised: int
    human_irreducible_objections: int
    saturated: bool
    reason: str = ""


class HumanHandoverDossier(BaseModel):
    """Final artifact emitted when the review loop saturates."""

    run_id: str
    goal: str
    status: EpistemicStatus
    generated_at: datetime = Field(default_factory=_utc_now)
    certified_claims: list[CertifiedClaimCard] = Field(default_factory=list)
    sideways_claims_discovered: list[CertifiedClaimCard] = Field(default_factory=list)
    killed_branch_count: int = 0
    null_result_count: int = 0
    dead_end_signatures: list[str] = Field(default_factory=list)
    saturation_history: list[SaturationSnapshot] = Field(default_factory=list)
    irreducible_human_uncertainties: list[str] = Field(default_factory=list)
    token_usage_summary: dict[str, Any] = Field(default_factory=dict)
    markdown_report: str = ""
