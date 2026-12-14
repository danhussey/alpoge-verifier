"""Runnable end-to-end demo exercising the full Alpöge B.6 pipeline with REAL Z3.

Demonstrates every mechanism from Alpöge's Remarks for the Reader:
  1. Epistemic contract & honest NULL_RESULT parity (E3 reports null_result).
  2. Parallelism with shared Control Objects (E1 over-certifies a negative control
     and is auto-killed by the real Z3 Oracle).
  3. Sideways arrival (E2 notices the primal bound fails on unconstrained integers
     and discovers the sharp non-vacuous dual inequality sideways!).
  4. Route around the claimant (5 blind failure-mode snipers, zero claimant CoT).
  5. Statement-only Blank-Slate independent re-derivation (real Z3 in empty workspace).
  6. Saturation detection & Human Expert Handover Dossier emission.
"""

from __future__ import annotations

import asyncio
import shutil
from pathlib import Path

from alpoge_verifier import (
    BlankSlateResult,
    ClaimSpec,
    ControlObject,
    EpistemicKernel,
    ExplorerReport,
    FailureModeVerdict,
    KernelConfig,
    MockScriptedBackend,
    SidewaysDiscovery,
)
from alpoge_verifier.plugins import FormalMathPlugin
from alpoge_verifier.runner import WorkerRunRequest, WorkerRunResult
from alpoge_verifier.schemas import ControlCheckResult, ControlRole, PriorArtDossier

# Locked specification for the primal goal
LOCKED_PRIMAL_SPEC = """
(declare-const x Real)
(declare-const y Real)
(assert (>= x 0.0))
(assert (>= y 0.0))
"""

# Sideways dual discovery: AM-GM quadratic dual (x + y)^2 >= 4*x*y for all real x, y
# while the negative control (x + y)^2 >= 5*x*y MUST FAIL (counterexample x=1, y=1)!
SIDEWAYS_DUAL_SPEC = """
(declare-const x Real)
(declare-const y Real)
"""

VALID_DUAL_SMT = """
(set-logic QF_NRA)
(declare-const x Real)
(declare-const y Real)
; Reusable algebraic identity helper (sound, does NOT over-certify negative controls)
(assert (= (- (* (+ x y) (+ x y)) (* 4.0 x y)) (* (- x y) (- x y))))
; TARGET_NEGATED_CONJECTURE_BEGIN
(assert (< (* (+ x y) (+ x y)) (* 4.0 x y)))
; TARGET_NEGATED_CONJECTURE_END
(check-sat)
"""

OVER_CERTIFYING_E1_SMT = """
(set-logic QF_NRA)
(declare-const x Real)
(declare-const y Real)
(assert (>= x 0.0))
(assert (>= y 0.0))
; BUGGY over-strong helper axiom that silently forces x = 0 and y = 0!
(assert (= x 0.0))
(assert (= y 0.0))
; TARGET_NEGATED_CONJECTURE_BEGIN
(assert (< (* (+ x y) (+ x y)) (* 4.0 x y)))
; TARGET_NEGATED_CONJECTURE_END
(check-sat)
"""

SHARED_CONTROLS = [
    ControlObject(
        control_id="CTRL_NEG_OVERSTRONG_5XY",
        name="False tightened bound (x+y)^2 >= 5xy",
        role=ControlRole.NEGATIVE_COUNTEREXAMPLE,
        description=(
            "Known false bound: fails at x=1, y=1 (4 < 5). Any proof helper that "
            "forces x=y=0 or over-certifies this control is auto-killed."
        ),
        specification="(assert (< (* (+ x y) (+ x y)) (* 5.0 x y)))\n(check-sat)",
        expected_outcome="must_fail_to_certify",
    ),
]


def build_demo_handler():
    def handler(req: WorkerRunRequest) -> WorkerRunResult:
        if req.role == "explorer":
            seed_id = req.metadata["seed_id"]
            if seed_id == "E1_DIRECT_CONSTRUCTIVE":
                (req.workspace / "attempt_e1.smt2").write_text(
                    OVER_CERTIFYING_E1_SMT, encoding="utf-8"
                )
                report = ExplorerReport(
                    seed_id=seed_id,
                    seed_strategy="direct",
                    status="survived_exploration",
                    first_unjustified_step="Helper reduction setting x=0, y=0.",
                    control_observations=[
                        ControlCheckResult(
                            control_id="CTRL_NEG_OVERSTRONG_5XY",
                            passed_discrimination=False,
                            observed="Claimant mistakenly ignored control failure.",
                        )
                    ],
                    candidate_claim=ClaimSpec(
                        claim_id="claim_e1_overstrong",
                        title="Direct bound via degenerate reduction",
                        formal_statement=LOCKED_PRIMAL_SPEC,
                        informal_statement="Claims (x+y)^2 >= 4xy via over-strong reduction.",
                        assumptions=["x >= 0", "y >= 0"],
                        artifact_files=["attempt_e1.smt2"],
                    ),
                    internal_notes="SECRET_CLAIMANT_COT_MUST_NEVER_LEAK_TO_CRITIC",
                )
                return WorkerRunResult(parsed=report, raw_text="ok", total_tokens=1200)

            if seed_id == "E2_DUAL_CONTRAPOSITIVE":
                (req.workspace / "sideways_dual.smt2").write_text(
                    VALID_DUAL_SMT, encoding="utf-8"
                )
                dual_claim = ClaimSpec(
                    claim_id="claim_e2_sideways_amgm_dual",
                    title="Unconstrained quadratic dual (x+y)^2 >= 4xy",
                    formal_statement=SIDEWAYS_DUAL_SPEC,
                    informal_statement=(
                        "For all real x, y, (x + y)^2 >= 4xy via non-negativity of (x - y)^2; "
                        "strictly separates from the 5xy negative control."
                    ),
                    assumptions=["x, y in Real"],
                    artifact_files=["sideways_dual.smt2"],
                    origin="sideways_dual",
                )
                report = ExplorerReport(
                    seed_id=seed_id,
                    seed_strategy="dual",
                    status="vacuous",
                    first_unjustified_step="Primal non-negativity constraint was unnecessary; pivoted to unconstrained dual.",
                    sideways_discoveries=[
                        SidewaysDiscovery(
                            claim=dual_claim,
                            why_discovered_sideways=(
                                "Observing (x+y)^2 - 4xy = (x-y)^2 drops the non-negativity "
                                "hypothesis while still failing on the 5xy control."
                            ),
                            preliminary_control_separation="At x=1, y=1: 4 >= 4 holds while 4 >= 5 fails.",
                        )
                    ],
                    dead_end_signature="Primal sign-restricted framing was redundant; dual is sharper.",
                    internal_notes="SECRET_E2_COT_MUST_NEVER_LEAK",
                )
                return WorkerRunResult(parsed=report, raw_text="ok", total_tokens=1800)

            # E3 & E4 honestly report null results / dead ends
            report = ExplorerReport(
                seed_id=seed_id,
                seed_strategy="other",
                status="null_result",
                first_unjustified_step="No discriminating Lyapunov functional found on this seed.",
                dead_end_signature=f"{seed_id}: no non-trivial invariant separated from controls.",
            )
            return WorkerRunResult(parsed=report, raw_text="null", total_tokens=600)

        if req.role == "blind_reviewer":
            mode_id = req.metadata["mode_id"]
            pass_idx = req.metadata["pass_index"]
            verdict = FailureModeVerdict(
                mode_id=mode_id,
                reviewer_pass=pass_idx,
                decision="CLEAR",
                objections=[],
                residual_uncertainty=(
                    "Confirm that QF_NRA Real semantics matches target physical/analytic domain."
                    if mode_id == "FM1_SPEC_FIDELITY"
                    else ""
                ),
            )
            return WorkerRunResult(parsed=verdict, raw_text="clear", total_tokens=500)

        if req.role == "blank_slater":
            # Independent statement-only proof written from scratch in empty workspace!
            (req.workspace / "independent_repro.smt2").write_text(
                VALID_DUAL_SMT, encoding="utf-8"
            )
            res = BlankSlateResult(
                claim_id=req.metadata["claim_id"],
                succeeded=True,
                repro_strategy_summary="Independently reproved via sum-of-squares expansion in QF_NRA.",
            )
            return WorkerRunResult(parsed=res, raw_text="reproved", total_tokens=900)

        raise ValueError(f"Unexpected worker role: {req.role}")

    return handler


async def main() -> None:
    out_root = Path("/tmp/alpoge_z3_demo")
    if out_root.exists():
        shutil.rmtree(out_root)
    plugin = FormalMathPlugin(
        preset_prior_art=PriorArtDossier(
            goal="Verify sharp quadratic invariant separating 4xy from 5xy control.",
            canonical_definitions=["Real arithmetic over QF_NRA."],
            known_barriers=["Over-constraining variables makes 5xy control vacuously unsat."],
        )
    )
    backend = MockScriptedBackend(build_demo_handler())
    kernel = EpistemicKernel(
        plugin=plugin,
        backend=backend,
        config=KernelConfig(
            ledger_root=out_root / "ledger",
            work_root=out_root / "work",
            max_review_passes=3,
            zero_novelty_streak_to_stop=2,
            require_blank_slate_repro=True,
        ),
        run_id="demo-z3-sideways",
    )

    dossier = await kernel.run(
        goal="Establish the tightest quadratic lower bound on (x + y)^2 separating from 5xy.",
        locked_spec=LOCKED_PRIMAL_SPEC,
        controls=SHARED_CONTROLS,
    )
    print(dossier.markdown_report)
    print(f"\nSaved dossier to: {kernel.ledger.run_dir / 'HANDOVER_DOSSIER.md'}")


if __name__ == "__main__":
    asyncio.run(main())
