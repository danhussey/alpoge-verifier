"""Tests for CertifiedMemoryBank, FailureRegime telemetry, and StepBackBenchmark."""

from __future__ import annotations

import shutil
from pathlib import Path

import pytest

from alpoge_verifier.benchmark import (
    StepBackBenchmark,
    default_lean4_calibration_ladder,
    seed_memory_bank_from_ladder,
)
from alpoge_verifier.memory_bank import CertifiedMemoryBank
from alpoge_verifier.runner import MockScriptedBackend, WorkerRunRequest, WorkerRunResult
from alpoge_verifier.schemas import (
    BlankSlateResult,
    CertifiedClaimCard,
    ClaimSpec,
    ExplorerReport,
    FailureModeVerdict,
)
from alpoge_verifier.telemetry import (
    BenchmarkAnalyzer,
    FailureRegime,
    TrialRecord,
    classify_failure_regime,
    exact_mcnemar_two_sided_p,
)


def _sample_card(
    claim_id: str = "L1_SQ",
    *,
    receipt: str = "abc123receipt",
    blank_slate: bool = True,
    modes: list[str] | None = None,
) -> CertifiedClaimCard:
    return CertifiedClaimCard(
        claim_id=claim_id,
        title="Integer square non-negativity",
        origin="primary",
        formal_statement="theorem sq_nonneg_int (x : Int) : 0 ≤ x * x :=",
        informal_statement="Squares of integers are non-negative.",
        assumptions=["Core Lean 4"],
        oracle_name="lean4_kernel_oracle",
        receipt_hash=receipt,
        cleared_failure_modes=modes if modes is not None else ["FM1_SPEC_FIDELITY"],
        blank_slate_reproved=blank_slate,
        artifact_snapshot_dir="/tmp/snap",
        interface_summary="0 <= x * x for all x : Int.",
    )


def test_memory_bank_enforces_zero_poisoning_admission_gate(tmp_path: Path) -> None:
    bank = CertifiedMemoryBank(tmp_path / "memory.sqlite3")

    # Reject missing oracle receipt
    with pytest.raises(ValueError, match="receipt_hash"):
        bank.admit_certified_card(_sample_card(receipt=""))

    # Reject unverified blank-slate when required
    with pytest.raises(ValueError, match="blank_slate_reproved"):
        bank.admit_certified_card(_sample_card(blank_slate=False), require_blank_slate=True)

    # Reject zero cleared blind failure modes
    with pytest.raises(ValueError, match="cleared blind failure modes"):
        bank.admit_certified_card(_sample_card(modes=[]))

    # Admit valid certified card + separate dead end
    assert bank.admit_certified_card(
        _sample_card(),
        tags=["int", "square", "quadratic"],
        reusable_snippet="theorem sq_nonneg_int (x : Int) : 0 ≤ x * x := ...",
    )
    bank.record_dead_end("Direct omega without squaring fails on nonlinear Int.")
    assert bank.count() == {"certified_claims": 1, "dead_ends": 1}

    dossier = bank.retrieve_prior_art(
        "Prove Cauchy-Schwarz quadratic inequality over Int",
        tags=["quadratic"],
    )
    assert len(dossier.entries) == 1
    assert "L1_SQ" in dossier.entries[0].identifier
    assert len(dossier.canonical_definitions) == 1
    assert len(dossier.known_barriers) == 1


def test_memory_bank_ingests_certified_musta_force_dossier(tmp_path: Path) -> None:
    dossier_path = (
        Path(__file__).resolve().parent.parent
        / "results"
        / "musta-force-2026-12-14"
        / "HANDOVER_DOSSIER.json"
    )
    if not dossier_path.is_file():
        pytest.skip("Certified MUSTA-FORCE dossier not present")

    bank = CertifiedMemoryBank(tmp_path / "musta_bank.sqlite3")
    stats = bank.ingest_handover_dossier_json(dossier_path)
    assert stats["admitted"] == 3
    assert stats["skipped"] == 0
    prior = bank.retrieve_prior_art("MUSTA FORCE linear advection stability")
    assert len(prior.entries) == 3


def test_failure_regime_classifier_and_mcnemar_analytics() -> None:
    assert classify_failure_regime(certified=True) == FailureRegime.SOLVED
    assert (
        classify_failure_regime(certified=False, stop_reasons=["MAX_TOTAL_TOKENS_EXCEEDED"])
        == FailureRegime.CONTEXT_ROTTED
    )
    assert (
        classify_failure_regime(certified=False, spec_integrity_ok=False)
        == FailureRegime.SPEC_DRIFT
    )
    assert (
        classify_failure_regime(certified=False, controls_separated=False)
        == FailureRegime.CONTROL_OVERCERTIFIED
    )
    assert (
        classify_failure_regime(
            certified=False, oracle_passed=True, critic_fatal_count=2
        )
        == FailureRegime.CRITIC_REJECTED
    )
    assert (
        classify_failure_regime(
            certified=False, oracle_passed=True, blank_slate_passed=False
        )
        == FailureRegime.BLANK_SLATE_FAILED
    )
    # Exact two-sided McNemar for (b=6, c=0): 2 * (1/64) = 0.03125
    assert exact_mcnemar_two_sided_p(6, 0) == pytest.approx(0.03125)

    trials = [
        TrialRecord(
            task_id=f"T{i}",
            tier=2,
            repeat_idx=0,
            model_tier="flash_lite",
            harness_name="naive_pass_at_3",
            memory_mode="cold",
            certified=(i == 0),
            regime=FailureRegime.SOLVED if i == 0 else FailureRegime.ORACLE_LOGIC_OR_SYNTAX_GAP,
            total_tokens=1000,
        )
        for i in range(6)
    ] + [
        TrialRecord(
            task_id=f"T{i}",
            tier=2,
            repeat_idx=0,
            model_tier="flash_lite",
            harness_name="alpoge_swarm",
            memory_mode="warm",
            certified=(i < 5),
            regime=FailureRegime.SOLVED if i < 5 else FailureRegime.EXPLORATION_STARVED,
            total_tokens=1200,
        )
        for i in range(6)
    ]

    analyzer = BenchmarkAnalyzer(trials)
    comp = analyzer.compare_paired(
        "flash_lite::naive_pass_at_3::cold",
        "flash_lite::alpoge_swarm::warm",
    )
    assert comp.candidate_only_wins == 4
    assert comp.baseline_only_wins == 0
    assert comp.regressed_task_ids == []
    assert comp.solve_rate_lift == pytest.approx(4 / 6)
    md = analyzer.render_markdown_report(
        benchmark_name="unit-test",
        comparisons=[("flash_lite::naive_pass_at_3::cold", "flash_lite::alpoge_swarm::warm")],
    )
    assert "zero task regressions" in md


@pytest.mark.skipif(
    shutil.which("lean") is None and not (Path.home() / ".elan" / "bin" / "lean").is_file(),
    reason="lean binary required",
)
async def test_seed_memory_bank_verifies_tier1_lean_ladder_live(tmp_path: Path) -> None:
    bank = CertifiedMemoryBank(tmp_path / "ladder_bank.sqlite3")
    ladder = default_lean4_calibration_ladder()
    admitted = await seed_memory_bank_from_ladder(
        bank, ladder, work_dir=tmp_path / "seed_work", require_lean_verification=True
    )
    assert admitted == ["L1_SQ_NONNEG_INT", "L2_AMGM_INT_SQ"]
    assert bank.count()["certified_claims"] == 2

    # Warm retrieval for L6_CYCLIC_THREE_VAR_INT should pull in L2_AMGM_INT_SQ!
    l6 = next(t for t in ladder if t.task_id == "L6_CYCLIC_THREE_VAR_INT")
    prior = bank.retrieve_prior_art(l6.goal, tags=l6.tags)
    ids = [e.identifier for e in prior.entries]
    assert any("L2_AMGM_INT_SQ" in i for i in ids)


@pytest.mark.skipif(
    shutil.which("lean") is None and not (Path.home() / ".elan" / "bin" / "lean").is_file(),
    reason="lean binary required",
)
async def test_stepback_benchmark_measures_warm_memory_lift_end_to_end(
    tmp_path: Path,
) -> None:
    """Proves StepBackBenchmark measures Cold failure vs Warm MemoryBank solve using real Lean 4."""
    ladder = default_lean4_calibration_ladder()
    l1 = ladder[0]
    bank = CertifiedMemoryBank(tmp_path / "warm_bank.sqlite3")
    await seed_memory_bank_from_ladder(
        bank, ladder, work_dir=tmp_path / "seed_work", require_lean_verification=True
    )

    l6 = next(t for t in ladder if t.task_id == "L6_CYCLIC_THREE_VAR_INT")
    valid_l6 = (
        l1.seed_lean_proof
        + "\n"
        + "theorem cyclic_three_var_int (a b c : Int) :\n"
        + "    a * b + b * c + c * a ≤ a * a + b * b + c * c := by\n"
        + "  have h1 := sq_nonneg_int (a - b)\n"
        + "  have h2 := sq_nonneg_int (b - c)\n"
        + "  have h3 := sq_nonneg_int (c - a)\n"
        + "  have e1 : (a - b) * (a - b) = a * a - a * b - (b * a - b * b) := by rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]\n"
        + "  have e2 : (b - c) * (b - c) = b * b - b * c - (c * b - c * c) := by rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]\n"
        + "  have e3 : (c - a) * (c - a) = c * c - c * a - (a * c - a * a) := by rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]\n"
        + "  have c1 : b * a = a * b := Int.mul_comm b a\n"
        + "  have c2 : c * b = b * c := Int.mul_comm c b\n"
        + "  have c3 : a * c = c * a := Int.mul_comm a c\n"
        + "  omega\n"
    )

    # Simulated weak model: solves L6 ONLY when the warm Memory Bank provides `sq_nonneg_int`!
    def weak_model_handler(req: WorkerRunRequest) -> WorkerRunResult:
        if req.role == "explorer":
            if "sq_nonneg_int" in req.prompt:
                (req.workspace / "proof.lean").write_text(valid_l6, encoding="utf-8")
                return WorkerRunResult(
                    parsed=ExplorerReport(
                        seed_id=req.metadata.get("seed_id", "naive"),
                        seed_strategy="warm_reuse",
                        status="survived_exploration",
                        first_unjustified_step="NONE",
                        candidate_claim=ClaimSpec(
                            claim_id="L6_warm",
                            title=l6.title,
                            formal_statement=l6.locked_spec,
                            informal_statement=l6.goal,
                            artifact_files=["proof.lean"],
                        ),
                    ),
                    raw_text="ok",
                    total_tokens=900,
                )
            return WorkerRunResult(
                parsed=ExplorerReport(
                    seed_id=req.metadata.get("seed_id", "naive"),
                    seed_strategy="cold",
                    status="null_result",
                    first_unjustified_step="Missing square non-negativity helper.",
                ),
                raw_text="null",
                total_tokens=800,
            )
        if req.role == "blind_reviewer":
            return WorkerRunResult(
                parsed=FailureModeVerdict(
                    mode_id=req.metadata["mode_id"],
                    reviewer_pass=req.metadata["pass_index"],
                    decision="CLEAR",
                ),
                raw_text="clear",
                total_tokens=300,
            )
        if req.role == "blank_slater":
            (req.workspace / "repro.lean").write_text(valid_l6, encoding="utf-8")
            return WorkerRunResult(
                parsed=BlankSlateResult(claim_id=req.metadata["claim_id"], succeeded=True),
                raw_text="repro",
                total_tokens=700,
            )
        raise AssertionError(req.role)

    bench = StepBackBenchmark(benchmark_name="mini-lift", output_dir=tmp_path / "bench")
    backend = MockScriptedBackend(weak_model_handler)

    t_naive = await bench.run_naive_pass_at_k(
        task=l6, backend=backend, model_tier="weak_m", repeat_idx=0, k_attempts=2
    )
    t_warm = await bench.run_alpoge_trial(
        task=l6,
        backend=backend,
        model_tier="weak_m",
        harness_name="alpoge_swarm",
        repeat_idx=0,
        memory_bank=bank,
    )
    assert t_naive.certified is False
    assert t_warm.certified is True
    assert t_warm.regime == FailureRegime.SOLVED

    md_path, json_path, md = bench.write_reports(
        comparisons=[("weak_m::naive_pass_at_2::cold", "weak_m::alpoge_swarm::warm")]
    )
    assert md_path.is_file() and json_path.is_file()
    assert "+100.0%" in md
