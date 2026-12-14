"""End-to-end tests of EpistemicKernel invariants with real Z3 verification."""

from __future__ import annotations

import shutil
from pathlib import Path

import pytest

from alpoge_verifier import (
    BlankSlateResult,
    ClaimSpec,
    ControlObject,
    EpistemicKernel,
    EpistemicStatus,
    ExplorerReport,
    FailureModeVerdict,
    KernelConfig,
    MockScriptedBackend,
    SidewaysDiscovery,
)
from alpoge_verifier.plugins import FormalMathPlugin
from alpoge_verifier.runner import WorkerRunRequest, WorkerRunResult
from alpoge_verifier.schemas import ControlRole, Objection, PriorArtDossier

VALID_SMT = """
(set-logic QF_NRA)
(declare-const x Real)
(declare-const y Real)
(assert (= (- (* (+ x y) (+ x y)) (* 4.0 x y)) (* (- x y) (- x y))))
; TARGET_NEGATED_CONJECTURE_BEGIN
(assert (< (* (+ x y) (+ x y)) (* 4.0 x y)))
; TARGET_NEGATED_CONJECTURE_END
(check-sat)
"""

BAD_CONTROL_SMT = """
(set-logic QF_NRA)
(declare-const x Real)
(declare-const y Real)
(assert (= x 0.0))
(assert (= y 0.0))
; TARGET_NEGATED_CONJECTURE_BEGIN
(assert (< (* (+ x y) (+ x y)) (* 4.0 x y)))
; TARGET_NEGATED_CONJECTURE_END
(check-sat)
"""

CONTROLS = [
    ControlObject(
        control_id="ctrl_5xy",
        name="False 5xy bound",
        role=ControlRole.NEGATIVE_COUNTEREXAMPLE,
        description="False at x=1, y=1.",
        specification="(assert (< (* (+ x y) (+ x y)) (* 5.0 x y)))\n(check-sat)",
        expected_outcome="must_fail_to_certify",
    )
]


@pytest.mark.skipif(shutil.which("z3") is None, reason="z3 binary required")
async def test_full_alpoge_pipeline_enforces_blinding_controls_sideways_and_blank_slate(
    tmp_path: Path,
) -> None:
    secret_cot = "TOP_SECRET_CLAIMANT_RATIONALE_DO_NOT_LEAK_9981"

    def handler(req: WorkerRunRequest) -> WorkerRunResult:
        if req.role == "explorer":
            seed = req.metadata["seed_id"]
            if seed == "E1_DIRECT_CONSTRUCTIVE":
                (req.workspace / "e1.smt2").write_text(BAD_CONTROL_SMT, encoding="utf-8")
                return WorkerRunResult(
                    parsed=ExplorerReport(
                        seed_id=seed,
                        seed_strategy="direct",
                        status="survived_exploration",
                        first_unjustified_step="Set x=0, y=0.",
                        candidate_claim=ClaimSpec(
                            claim_id="e1_claim",
                            title="Over-certifying direct claim",
                            formal_statement="(declare-const x Real)\n(declare-const y Real)",
                            informal_statement="Cheats via x=y=0",
                            artifact_files=["e1.smt2"],
                        ),
                        internal_notes=secret_cot,
                    ),
                    raw_text="e1",
                    total_tokens=100,
                )
            if seed == "E2_DUAL_CONTRAPOSITIVE":
                (req.workspace / "e2_dual.smt2").write_text(VALID_SMT, encoding="utf-8")
                return WorkerRunResult(
                    parsed=ExplorerReport(
                        seed_id=seed,
                        seed_strategy="dual",
                        status="vacuous",
                        first_unjustified_step="Original framing vacuous; pivoted sideways.",
                        sideways_discoveries=[
                            SidewaysDiscovery(
                                claim=ClaimSpec(
                                    claim_id="e2_sideways_claim",
                                    title="Sideways quadratic dual",
                                    formal_statement="(declare-const x Real)\n(declare-const y Real)",
                                    informal_statement="(x+y)^2 >= 4xy for all reals.",
                                    assumptions=["x, y in Real"],
                                    artifact_files=["e2_dual.smt2"],
                                ),
                                why_discovered_sideways="Dual identity (x-y)^2 >= 0.",
                                preliminary_control_separation="Fails 5xy control at (1,1).",
                            )
                        ],
                        internal_notes=secret_cot,
                    ),
                    raw_text="e2",
                    total_tokens=150,
                )
            return WorkerRunResult(
                parsed=ExplorerReport(
                    seed_id=seed,
                    seed_strategy="other",
                    status="null_result",
                    first_unjustified_step="Nothing survived.",
                    dead_end_signature=f"{seed} dead end",
                ),
                raw_text="null",
                total_tokens=50,
            )

        if req.role == "blind_reviewer":
            return WorkerRunResult(
                parsed=FailureModeVerdict(
                    mode_id=req.metadata["mode_id"],
                    reviewer_pass=req.metadata["pass_index"],
                    decision="CLEAR",
                    objections=[],
                ),
                raw_text="clear",
                total_tokens=40,
            )

        if req.role == "blank_slater":
            (req.workspace / "repro.smt2").write_text(VALID_SMT, encoding="utf-8")
            return WorkerRunResult(
                parsed=BlankSlateResult(
                    claim_id=req.metadata["claim_id"],
                    succeeded=True,
                    repro_strategy_summary="Independent sum-of-squares proof.",
                ),
                raw_text="repro",
                total_tokens=80,
            )

        raise AssertionError(f"Unexpected role: {req.role}")

    backend = MockScriptedBackend(handler)
    plugin = FormalMathPlugin(
        preset_prior_art=PriorArtDossier(goal="Quadratic lower bound")
    )
    kernel = EpistemicKernel(
        plugin=plugin,
        backend=backend,
        config=KernelConfig(
            ledger_root=tmp_path / "ledger",
            work_root=tmp_path / "work",
            max_review_passes=4,
            zero_novelty_streak_to_stop=2,
            require_blank_slate_repro=True,
        ),
        run_id="test-e2e",
    )

    dossier = await kernel.run(
        goal="Establish tightest bound separating 4xy from 5xy.",
        locked_spec="(declare-const x Real)\n(declare-const y Real)",
        controls=CONTROLS,
    )

    # 1. E1 was auto-killed by negative control; ONLY E2 sideways claim certified!
    assert dossier.status == EpistemicStatus.HANDED_OVER
    assert len(dossier.certified_claims) == 0
    assert len(dossier.sideways_claims_discovered) == 1
    card = dossier.sideways_claims_discovered[0]
    assert card.claim_id == "e2_sideways_claim"
    assert card.blank_slate_reproved is True
    assert len(card.cleared_failure_modes) == 5

    # 2. Honest null results were tracked cleanly
    assert dossier.null_result_count == 2

    # 3. Blinding invariant: NO blind reviewer EVER saw claimant secret CoT, and all were read-only!
    reviewer_reqs = [r for r in backend.recorded_requests if r.role == "blind_reviewer"]
    assert len(reviewer_reqs) == 10  # 5 failure modes x 2 passes before saturation!
    for r in reviewer_reqs:
        assert r.read_only is True
        assert r.allow_run_command is False
        assert secret_cot not in r.prompt
        assert secret_cot not in r.system_instructions

    # 4. Blank-Slater isolation: fresh workspace, ZERO claimant proof file contents in prompt!
    bs_reqs = [r for r in backend.recorded_requests if r.role == "blank_slater"]
    assert len(bs_reqs) == 1
    assert secret_cot not in bs_reqs[0].prompt
    assert "e2_dual.smt2" not in bs_reqs[0].prompt

    # 5. Saturation triggered after 2 zero-novelty passes (not waiting for max=4)
    assert len(dossier.saturation_history) == 2
    assert dossier.saturation_history[-1].saturated is True
    assert (kernel.ledger.run_dir / "HANDOVER_DOSSIER.md").is_file()


@pytest.mark.skipif(shutil.which("z3") is None, reason="z3 binary required")
async def test_blank_slate_failure_blocks_escalation(tmp_path: Path) -> None:
    def handler(req: WorkerRunRequest) -> WorkerRunResult:
        if req.role == "explorer":
            if req.metadata["seed_id"] == "E1_DIRECT_CONSTRUCTIVE":
                (req.workspace / "p.smt2").write_text(VALID_SMT, encoding="utf-8")
                return WorkerRunResult(
                    parsed=ExplorerReport(
                        seed_id=req.metadata["seed_id"],
                        seed_strategy="direct",
                        status="survived_exploration",
                        first_unjustified_step="NONE",
                        candidate_claim=ClaimSpec(
                            claim_id="c_fragile",
                            title="Fragile claim",
                            formal_statement="(declare-const x Real)\n(declare-const y Real)",
                            informal_statement="Passes oracle & critics, fails blank slate.",
                            artifact_files=["p.smt2"],
                        ),
                    ),
                    raw_text="ok",
                )
            return WorkerRunResult(
                parsed=ExplorerReport(
                    seed_id=req.metadata["seed_id"],
                    seed_strategy="other",
                    status="null_result",
                    first_unjustified_step="none",
                ),
                raw_text="null",
            )
        if req.role == "blind_reviewer":
            return WorkerRunResult(
                parsed=FailureModeVerdict(
                    mode_id=req.metadata["mode_id"],
                    reviewer_pass=req.metadata["pass_index"],
                    decision="CLEAR",
                ),
                raw_text="clear",
            )
        if req.role == "blank_slater":
            # Even if Blank Slater claims succeeded=True without a valid proof,
            # the Kernel MUST run the deterministic Oracle and reject it!
            return WorkerRunResult(
                parsed=BlankSlateResult(
                    claim_id=req.metadata["claim_id"],
                    succeeded=True,
                    repro_strategy_summary="Bluffed without writing proof!",
                ),
                raw_text="bluff",
            )
        raise AssertionError(req.role)

    kernel = EpistemicKernel(
        plugin=FormalMathPlugin(skip_lit_scout=True),
        backend=MockScriptedBackend(handler),
        config=KernelConfig(
            ledger_root=tmp_path / "ledger",
            work_root=tmp_path / "work",
            max_review_passes=2,
            zero_novelty_streak_to_stop=1,
            require_blank_slate_repro=True,
        ),
    )
    dossier = await kernel.run(
        goal="Test blank-slate gate",
        locked_spec="(declare-const x Real)\n(declare-const y Real)",
        controls=CONTROLS,
    )
    assert dossier.status == EpistemicStatus.NULL_RESULT
    assert dossier.certified_claims == []


@pytest.mark.skipif(shutil.which("z3") is None, reason="z3 binary required")
async def test_blind_reviewer_fatal_objection_triggers_revision_cycle(
    tmp_path: Path,
) -> None:
    review_calls = 0

    def handler(req: WorkerRunRequest) -> WorkerRunResult:
        nonlocal review_calls
        if req.role == "explorer":
            if req.metadata["seed_id"] != "E1_DIRECT_CONSTRUCTIVE":
                return WorkerRunResult(
                    parsed=ExplorerReport(
                        seed_id=req.metadata["seed_id"],
                        seed_strategy="other",
                        status="null_result",
                        first_unjustified_step="none",
                    ),
                    raw_text="null",
                )
            (req.workspace / "p.smt2").write_text(VALID_SMT, encoding="utf-8")
            return WorkerRunResult(
                parsed=ExplorerReport(
                    seed_id="E1_DIRECT_CONSTRUCTIVE",
                    seed_strategy="direct",
                    status="survived_exploration",
                    first_unjustified_step="NONE",
                    candidate_claim=ClaimSpec(
                        claim_id=f"c_rev_{req.metadata['cycle']}",
                        title="Claim under revision",
                        formal_statement="(declare-const x Real)\n(declare-const y Real)",
                        informal_statement="Revised after critic objection.",
                        artifact_files=["p.smt2"],
                    ),
                ),
                raw_text="ok",
            )
        if req.role == "blind_reviewer":
            review_calls += 1
            # On cycle 0, FM1 raises a fatal objection; on cycle 1, all clear!
            if req.metadata["claim_id"] == "c_rev_0" and req.metadata["mode_id"] == "FM1_SPEC_FIDELITY":
                return WorkerRunResult(
                    parsed=FailureModeVerdict(
                        mode_id="FM1_SPEC_FIDELITY",
                        reviewer_pass=req.metadata["pass_index"],
                        decision="OBJECTION",
                        objections=[
                            Objection(
                                mode_id="FM1_SPEC_FIDELITY",
                                severity="fatal",
                                location="p.smt2:1",
                                summary="Missing explicit domain remark.",
                                falsification_test="Inspect declaration block.",
                            )
                        ],
                    ),
                    raw_text="objection",
                )
            return WorkerRunResult(
                parsed=FailureModeVerdict(
                    mode_id=req.metadata["mode_id"],
                    reviewer_pass=req.metadata["pass_index"],
                    decision="CLEAR",
                ),
                raw_text="clear",
            )
        if req.role == "blank_slater":
            (req.workspace / "repro.smt2").write_text(VALID_SMT, encoding="utf-8")
            return WorkerRunResult(
                parsed=BlankSlateResult(
                    claim_id=req.metadata["claim_id"],
                    succeeded=True,
                ),
                raw_text="repro",
            )
        raise AssertionError(req.role)

    kernel = EpistemicKernel(
        plugin=FormalMathPlugin(skip_lit_scout=True),
        backend=MockScriptedBackend(handler),
        config=KernelConfig(
            ledger_root=tmp_path / "ledger",
            work_root=tmp_path / "work",
            max_revision_cycles=1,
            max_review_passes=2,
            zero_novelty_streak_to_stop=1,
        ),
    )
    dossier = await kernel.run(
        goal="Test critic rejection -> revision",
        locked_spec="(declare-const x Real)\n(declare-const y Real)",
        controls=CONTROLS,
    )
    assert len(dossier.certified_claims) == 1
    assert dossier.certified_claims[0].claim_id == "c_rev_1"
    assert review_calls >= 10
