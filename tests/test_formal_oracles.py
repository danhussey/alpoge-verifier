"""Tests for Lean4Oracle static/axiom/spec-lock auditing and real Z3FormalCSOracle execution."""

from __future__ import annotations

import shutil
from pathlib import Path

import pytest

from alpoge_verifier.plugins.formal_math import (
    Lean4Oracle,
    Z3FormalCSOracle,
    parse_lean_print_axioms,
    strip_lean_comments,
)
from alpoge_verifier.schemas import ClaimSpec, ControlObject, ControlRole


def test_strip_lean_comments_handles_nested_blocks_and_line_comments() -> None:
    src = """
    -- sorry in line comment should be ignored
    /- outer comment /- nested sorry -/ still comment -/
    theorem ok : 1 + 1 = 2 := rfl
    """
    stripped = strip_lean_comments(src)
    assert "sorry" not in stripped
    assert "theorem ok : 1 + 1 = 2 := rfl" in stripped


def test_lean4_static_audit_rejects_sorry_axiom_and_spec_tampering() -> None:
    oracle = Lean4Oracle()
    locked = "theorem foo (n : Nat) : n + 0 = n :="

    clean_src = "theorem foo (n : Nat) : n + 0 = n := Nat.add_zero n"
    ok, forbidden, diags = oracle.static_audit(clean_src, locked)
    assert ok is True
    assert forbidden == []
    assert diags == []

    sorry_src = "theorem foo (n : Nat) : n + 0 = n := by sorry"
    ok, forbidden, _ = oracle.static_audit(sorry_src, locked)
    assert ok is False
    assert "sorry" in forbidden

    custom_ax_src = "axiom magic : False\ntheorem foo (n : Nat) : n + 0 = n := False.elim magic"
    ok, forbidden, _ = oracle.static_audit(custom_ax_src, locked)
    assert ok is False
    assert "custom_axiom" in forbidden

    weakened_src = "theorem foo (n : Nat) (h : n = 0) : n + 0 = n := Nat.add_zero n"
    ok, _, diags = oracle.static_audit(weakened_src, locked)
    assert ok is False
    assert any("Locked formal specification" in d for d in diags)


def test_parse_lean_print_axioms() -> None:
    stdout = (
        "'foo' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
        "'bar' depends on axioms: [sorryAx, propext]\n"
    )
    axioms = parse_lean_print_axioms(stdout)
    assert axioms == ["propext", "Classical.choice", "Quot.sound", "sorryAx"]


@pytest.mark.skipif(shutil.which("z3") is None, reason="z3 binary required")
async def test_z3_oracle_verifies_sound_proof_and_separates_negative_control(
    tmp_path: Path,
) -> None:
    smt = """
    (set-logic QF_NRA)
    (declare-const x Real)
    (declare-const y Real)
    (assert (= (- (* (+ x y) (+ x y)) (* 4.0 x y)) (* (- x y) (- x y))))
    ; TARGET_NEGATED_CONJECTURE_BEGIN
    (assert (< (* (+ x y) (+ x y)) (* 4.0 x y)))
    ; TARGET_NEGATED_CONJECTURE_END
    (check-sat)
    """
    (tmp_path / "proof.smt2").write_text(smt, encoding="utf-8")
    claim = ClaimSpec(
        claim_id="c1",
        title="AM-GM square",
        formal_statement="(declare-const x Real)\n(declare-const y Real)",
        informal_statement="(x+y)^2 >= 4xy",
        artifact_files=["proof.smt2"],
    )
    controls = [
        ControlObject(
            control_id="ctrl_5xy",
            name="False 5xy bound",
            role=ControlRole.NEGATIVE_COUNTEREXAMPLE,
            description="Must fail at x=1, y=1.",
            specification="(assert (< (* (+ x y) (+ x y)) (* 5.0 x y)))\n(check-sat)",
            expected_outcome="must_fail_to_certify",
        )
    ]

    report = await Z3FormalCSOracle().verify(
        claim=claim,
        workspace=tmp_path,
        locked_spec="(declare-const x Real)\n(declare-const y Real)",
        controls=controls,
    )
    assert report.passed is True
    assert report.target_verified is True
    assert report.controls_separated is True
    assert len(report.control_results) == 1
    assert report.control_results[0].passed_discrimination is True


@pytest.mark.skipif(shutil.which("z3") is None, reason="z3 binary required")
async def test_z3_oracle_kills_branch_that_over_certifies_negative_control(
    tmp_path: Path,
) -> None:
    smt = """
    (set-logic QF_NRA)
    (declare-const x Real)
    (declare-const y Real)
    ; Cheating helper forces x=0, y=0 so even the FALSE 5xy control becomes unsat!
    (assert (= x 0.0))
    (assert (= y 0.0))
    ; TARGET_NEGATED_CONJECTURE_BEGIN
    (assert (< (* (+ x y) (+ x y)) (* 4.0 x y)))
    ; TARGET_NEGATED_CONJECTURE_END
    (check-sat)
    """
    (tmp_path / "cheat.smt2").write_text(smt, encoding="utf-8")
    claim = ClaimSpec(
        claim_id="c_cheat",
        title="Over-constrained cheat",
        formal_statement="(declare-const x Real)\n(declare-const y Real)",
        informal_statement="Cheats by forcing x=y=0",
        artifact_files=["cheat.smt2"],
    )
    controls = [
        ControlObject(
            control_id="ctrl_5xy",
            name="False 5xy bound",
            role=ControlRole.NEGATIVE_COUNTEREXAMPLE,
            description="Must fail at x=1, y=1.",
            specification="(assert (< (* (+ x y) (+ x y)) (* 5.0 x y)))\n(check-sat)",
            expected_outcome="must_fail_to_certify",
        )
    ]

    report = await Z3FormalCSOracle().verify(
        claim=claim,
        workspace=tmp_path,
        locked_spec="(declare-const x Real)\n(declare-const y Real)",
        controls=controls,
    )
    assert report.passed is False
    assert report.target_verified is True
    assert report.controls_separated is False
    assert report.control_results[0].passed_discrimination is False


@pytest.mark.skipif(shutil.which("z3") is None, reason="z3 binary required")
async def test_z3_oracle_detects_vacuous_contradictory_premises(tmp_path: Path) -> None:
    smt = """
    (set-logic QF_LRA)
    (declare-const x Real)
    (assert (> x 1.0))
    (assert (< x 0.0))
    ; TARGET_NEGATED_CONJECTURE_BEGIN
    (assert (= x 999.0))
    ; TARGET_NEGATED_CONJECTURE_END
    (check-sat)
    """
    (tmp_path / "vacuous.smt2").write_text(smt, encoding="utf-8")
    claim = ClaimSpec(
        claim_id="c_vac",
        title="Vacuous proof",
        formal_statement="(declare-const x Real)",
        informal_statement="Contradictory premises",
        artifact_files=["vacuous.smt2"],
    )
    report = await Z3FormalCSOracle().verify(
        claim=claim,
        workspace=tmp_path,
        locked_spec="(declare-const x Real)",
        controls=[],
    )
    assert report.passed is False
    assert report.target_verified is False
    assert any("VACUITY DETECTED" in d for d in report.diagnostics)


@pytest.mark.skipif(
    shutil.which("lean") is None and not (Path.home() / ".elan" / "bin" / "lean").is_file(),
    reason="lean binary required",
)
async def test_lean4_oracle_verifies_real_lean_proof_and_separates_control(
    tmp_path: Path,
) -> None:
    locked = "theorem two_mul_le_sq_add_sq (a b : Int) : 2 * a * b ≤ a * a + b * b :="
    lean_src = (
        "private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by\n"
        "  cases Int.le_total 0 x with\n"
        "  | inl h => exact Int.mul_nonneg h h\n"
        "  | inr h =>\n"
        "    have hn : 0 ≤ -x := by omega\n"
        "    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg hn hn\n"
        "    rw [Int.neg_mul_neg] at hmul\n"
        "    exact hmul\n"
        "\n"
        "theorem two_mul_le_sq_add_sq (a b : Int) : 2 * a * b ≤ a * a + b * b := by\n"
        "  have h : 0 ≤ (a - b) * (a - b) := sq_nonneg (a - b)\n"
        "  have hexp : (a - b) * (a - b) = a * a + b * b - 2 * a * b := by\n"
        "    have h1 : (a - b) * (a - b) = a * a - a * b - (b * a - b * b) := by\n"
        "      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]\n"
        "    have h2 : b * a = a * b := Int.mul_comm b a\n"
        "    have h3 : 2 * a * b = a * b + a * b := by\n"
        "      rw [Int.mul_assoc, Int.two_mul]\n"
        "    omega\n"
        "  omega\n"
    )
    (tmp_path / "proof.lean").write_text(lean_src, encoding="utf-8")
    claim = ClaimSpec(
        claim_id="lean_sq",
        title="2ab <= a^2 + b^2",
        formal_statement=locked,
        informal_statement="For all integers a, b, 2ab <= a^2 + b^2.",
        artifact_files=["proof.lean"],
    )
    controls = [
        ControlObject(
            control_id="ctrl_3ab_false",
            name="False 3ab <= a^2 + b^2",
            role=ControlRole.NEGATIVE_COUNTEREXAMPLE,
            description="False at a=1, b=1.",
            specification=(
                "example (a b : Int) : 3 * a * b ≤ a * a + b * b := by\n"
                "  have h := two_mul_le_sq_add_sq a b\n"
                "  omega"
            ),
            expected_outcome="must_fail_to_certify",
        )
    ]

    report = await Lean4Oracle(require_independent_checker=True).verify(
        claim=claim,
        workspace=tmp_path,
        locked_spec=locked,
        controls=controls,
    )
    assert report.passed is True, f"Lean4Oracle diagnostics: {report.diagnostics}\nstderr: {report.stderr_excerpt}"
    assert report.target_verified is True
    assert report.controls_separated is True
    assert report.spec_integrity_ok is True
    assert all(ax in {"propext", "Classical.choice", "Quot.sound"} for ax in report.axioms_used)
    assert len(report.control_results) == 1
    assert report.control_results[0].passed_discrimination is True

