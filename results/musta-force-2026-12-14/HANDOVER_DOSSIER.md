# Human Expert Handover Dossier (`musta-force-certified-01`)

**Research Goal:** Prove or refute in full generality whether replacing dt by alpha*dt in Toro's k-stage MUSTA-FORCE scheme for linear advection has stability threshold 1 - 2^(1-k), and certify the true general-k theorems in pure core Lean 4.36.0.
**Final Status:** `handed_over`

## 1. Machine-Certified Claims
### `E2_SIDEWAYS_DUAL_AND_GPI_MAIN` — Two Exact Sideways Origins of 1 - 2^(1 - k): LF-Biased Recursive FORCE Threshold and Canonical 2-Cell MUSTA-FORCE G(pi) Limit (`sideways_dual`)
- **Oracle:** `lean4_kernel_oracle` | **Receipt SHA-256:** `e3cb23a2250c7471...`
- **Blank-Slate Independent Re-derivation:** `True`
- **Blind Failure Modes Cleared:** FM1_SPEC_FIDELITY, FM2_CONTROL_DISCRIMINATION, FM3_VACUITY_AND_TOTALIZATION, FM4_BOUNDARY_AND_EDGE_JOINTS, FM5_AXIOM_AND_KERNEL_HYGIENE
- **Snapshot:** `/Users/danielhussey/.gemini/antigravity/scratch/alpoge-verifier/runs_workflow/ledger/musta-force-certified-01/certified_snapshots/E2_SIDEWAYS_DUAL_AND_GPI_MAIN`
- **Formal Statement:**
```text
theorem D_rec_leading_le_one_iff {alpha : Rat} (halpha : (0 : Rat) < alpha) (k : Nat) : (1 - (1 / 2 : Rat) ^ (k - 1)) / alpha ≤ 1 ↔ 1 - (1 / 2 : Rat) ^ (k - 1) ≤ alpha
theorem D_rec_small_c_stable_iff {alpha : Rat} (halpha : (0 : Rat) < alpha) {k : Nat} (hk : 2 ≤ k) : (∃ c : Rat, (0 : Rat) < c ∧ c ≤ D_rec alpha c k ∧ c * D_rec alpha c k ≤ 1) ↔ 1 - (1 / 2 : Rat) ^ (k - 1) < alpha
theorem musta_Gpi_error_bounds {c : Rat} (hc0 : (0 : Rat) < c) (hc1 : c ≤ 1) {k : Nat} (_hk : 1 ≤ k) : -(5 * (c * c)) ≤ musta_Gpi c k - (1 - (1 / 2 : Rat) ^ (k - 1)) ∧ musta_Gpi c k - (1 - (1 / 2 : Rat) ^ (k - 1)) ≤ -((1 / 2 : Rat) * (c * c))
theorem musta_Gpi_small_c_limit {k : Nat} (hk : 1 ≤ k) {eps : Rat} (heps : (0 : Rat) < eps) : ∃ delta : Rat, (0 : Rat) < delta ∧ ∀ c : Rat, (0 : Rat) < c → c < delta → Rat.abs (musta_Gpi c k - (1 - (1 / 2 : Rat) ^ (k - 1))) < eps
```
- **Assumptions:** Pure core Lean 4.36.0 (Rat/Int/Nat, zero external imports, standard axioms [propext, Classical.choice, Quot.sound] only)., Locked canonical 2-cell MUSTA-FORCE recurrence (musta_D0, musta_r, musta_state, musta_Deff) preserved verbatim (with Lean 4.36.0 semicolon disambiguator after let before unary -S, yielding identical kernel term)., For D_rec theorems: alpha > 0 (and k >= 2 for the complete small-CFL stability iff)., For musta_Gpi theorems: alpha = 1 (nu = c), k >= 1, and 0 < c <= 1 for the uniform quadratic error bounds.
- **Interface Summary:** While the primary conjecture alpha = 1 - 2^(1-k) is FALSE for canonical 2-cell MUSTA-FORCE (whose true small-c threshold is alpha >= 2^(-k), refuted at k=1,2,3 and both negative controls), the exact formula 1 - 2^(1-k) = 1 - (1/2)^(k-1) arises identically in two machine-verified sideways theorems: (1) for the LF-biased recursive FORCE family D_rec (obtained by (k-1)-fold LF averaging from Richtmyer), c * D_rec -> (1 - (1/2)^(k-1)) / alpha, which is <= 1 iff alpha >= 1 - (1/2)^(k-1) and yields small-CFL Von Neumann stability iff alpha > 1 - (1/2)^(k-1) for all k >= 2; and (2) for canonical 2-cell MUSTA-FORCE at alpha = 1, the sawtooth amplification factor G(pi) = 1 - 2 * c * musta_Deff c k satisfies the uniform quadratic bound -5*c^2 <= G(pi) - (1 - (1/2)^(k-1)) <= -(1/2)*c^2 for all k >= 1 and 0 < c <= 1, converging to 1 - (1/2)^(k-1) as c -> 0+. Machine-verified by Lean 4.36.0 + leanchecker (axioms=['propext', 'Classical.choice', 'Quot.sound'], controls separated, 5/5 blind snipers cleared, blank-slate independently reproved).

### `E1_MUSTA_FORCE_CLOSED_FORM` — Exact Closed-Form Formulas for Canonical 2-Cell MUSTA-FORCE State and Effective Dissipation (`primary`)
- **Oracle:** `lean4_kernel_oracle` | **Receipt SHA-256:** `d1af9dde498ec5bc...`
- **Blank-Slate Independent Re-derivation:** `True`
- **Blind Failure Modes Cleared:** FM1_SPEC_FIDELITY, FM2_CONTROL_DISCRIMINATION, FM3_VACUITY_AND_TOTALIZATION, FM4_BOUNDARY_AND_EDGE_JOINTS, FM5_AXIOM_AND_KERNEL_HYGIENE
- **Snapshot:** `/Users/danielhussey/.gemini/antigravity/scratch/alpoge-verifier/runs_workflow/ledger/musta-force-certified-01/certified_snapshots/E1_MUSTA_FORCE_CLOSED_FORM`
- **Formal Statement:**
```text
theorem musta_state_closed_form (nu : Rat) (n : Nat) :
    (1 - musta_r nu) * (-(musta_state nu n).1) = nu * (1 - (musta_r nu) ^ n) ∧
    (musta_state nu n).2 = (musta_r nu) ^ n

theorem musta_Deff_closed_form_mul (nu : Rat) (n : Nat) (hnu : nu ≠ 0) :
    nu * (1 - musta_r nu) * musta_Deff nu (n + 1) = nu * nu + (musta_r nu) ^ (n + 2)

theorem musta_Deff_closed_form (nu : Rat) (n : Nat) (hnu : nu ≠ 0) :
    musta_Deff nu (n + 1) =
      (nu * nu + (musta_r nu) ^ (n + 2)) / (nu * (1 - musta_r nu))
```
- **Assumptions:** Pure core Lean 4.36.0 Rat arithmetic with no Mathlib and standard axioms only ([propext, Classical.choice, Quot.sound]), For musta_state_closed_form: arbitrary nu : Rat and n : Nat (no nonzero hypothesis required), For musta_Deff_closed_form, musta_Deff_closed_form_mul, and musta_Deff_closed_form_poly: nu ≠ 0 and stage count k = n + 1 ≥ 1
- **Interface Summary:** By induction on n : Nat, Toro's canonical 2-cell MUSTA-FORCE recurrence satisfies D(n) = r(nu)^n and (1 - r(nu))*(-S(n)) = nu*(1 - r(nu)^n) for all nu : Rat and n : Nat, where r(nu) = (1 - nu^2)/2 and 1 - r(nu) = (1 + nu^2)/2 > 0. For all nu ≠ 0 and stage count k = n + 1, using D0(nu) = (1 - r(nu))/nu and (1 - r(nu))^2 = nu^2 + r(nu)^2, the effective dissipation simplifies to the exact closed form musta_Deff nu (n + 1) = (nu^2 + r(nu)^(n + 2)) / (nu * (1 - r(nu))) = 2 * (nu^2 + r(nu)^(n + 2)) / (nu * (1 + nu^2)). Machine-verified by Lean 4.36.0 + leanchecker (axioms=['propext', 'Classical.choice', 'Quot.sound'], controls separated, 5/5 blind snipers cleared, blank-slate independently reproved).

### `E3_COUNTEREXAMPLE_AND_ALPHA1_STABILITY` — Concrete Refutation of alpha = 1 - 2^(1-k) and General-k Stability of Standard (alpha = 1) 2-Cell MUSTA-FORCE (`primary`)
- **Oracle:** `lean4_kernel_oracle` | **Receipt SHA-256:** `c2d28c91a570d87d...`
- **Blank-Slate Independent Re-derivation:** `True`
- **Blind Failure Modes Cleared:** FM1_SPEC_FIDELITY, FM2_CONTROL_DISCRIMINATION, FM3_VACUITY_AND_TOTALIZATION, FM4_BOUNDARY_AND_EDGE_JOINTS, FM5_AXIOM_AND_KERNEL_HYGIENE
- **Snapshot:** `/Users/danielhussey/.gemini/antigravity/scratch/alpoge-verifier/runs_workflow/ledger/musta-force-certified-01/certified_snapshots/E3_COUNTEREXAMPLE_AND_ALPHA1_STABILITY`
- **Formal Statement:**
```text
theorem refutation_k2_alpha_half_c1 : musta_Deff (1 / 2) 2 < 1
theorem refutation_k3_alpha_three_quarters_c1 : musta_Deff (3 / 4) 3 < 1
theorem refutation_k3_small_c_alpha_quarter_stable : (1 / 100 : Rat) ≤ musta_Deff (1 / 400) 3 ∧ (1 / 100 : Rat) * musta_Deff (1 / 400) 3 ≤ 1
theorem musta_Deff_closed_form (nu : Rat) (hnu : nu ≠ 0) (k : Nat) (hk : 1 ≤ k) : nu * (1 + nu * nu) * musta_Deff nu k = 2 * nu * nu + 2 * (musta_r nu) ^ (k + 1)
theorem musta_alpha1_stable (k : Nat) (hk : 1 ≤ k) (c : Rat) (hc0 : 0 < c) (hc1 : c ≤ 1) : c ≤ musta_Deff c k ∧ c * musta_Deff c k ≤ 1
```
- **Assumptions:** Pure core Lean 4.36.0 over Rat/Int/Nat with standard axioms [propext, Classical.choice, Quot.sound] only (no Mathlib, no sorry, no native_decide)., Canonical locked 2-cell MUSTA-FORCE definitions musta_D0, musta_r, musta_state, musta_Deff (with a single Lean 4.36 disambiguating semicolon after `let (S, D) := musta_state nu (k - 1);` so leading `-S` parses as unary negation rather than infix subtraction)., For musta_alpha1_stable: stage count k >= 1 and CFL number c : Rat with 0 < c ∧ c <= 1., Von Neumann stability criterion for 3-point linear advection flux with effective dissipation D_eff and global CFL c > 0: c <= D_eff ∧ c * D_eff <= 1.
- **Interface Summary:** In Toro's canonical 2-cell MUSTA-FORCE linear advection scheme, the conjectured formula alpha = 1 - 2^(1 - k) is FALSE as a universal stability threshold: it fails sufficiency at c = 1 (for k = 2, alpha = 1/2 gives D_eff = 31/32 < 1; for k = 3, alpha = 3/4 gives D_eff = 23689/24576 < 1) and fails necessity at small c (at k = 3, c = 1/100, alpha = 1/4 < 3/4 IS stable). By contrast, deriving the exact general-k rational closed form nu*(1 + nu^2)*D_eff(nu, k) = 2*nu^2 + 2*r(nu)^(k+1) proves that standard alpha = 1 2-cell MUSTA-FORCE is Von Neumann stable (c <= D_eff(c, k) and c * D_eff(c, k) <= 1) for EVERY stage count k >= 1 and EVERY 0 < c <= 1. Machine-verified by Lean 4.36.0 + leanchecker (axioms=['propext', 'Classical.choice', 'Quot.sound'], controls separated, 5/5 blind snipers cleared, blank-slate independently reproved).

## 2. Branch Attrition & Control Discipline
- Branches killed by controls / vacuity: **0**
- Honest null results reported: **0**

## 3. Review Saturation Trace
- Pass 1: total_objections=0, novel=0, human_irreducible=0, saturated=True (Zero novel actionable objections across 1 consecutive independent passes (pass 1).)
- Pass 2: total_objections=0, novel=0, human_irreducible=0, saturated=True (Zero novel actionable objections across 1 consecutive independent passes (pass 2).)
- Pass 3: total_objections=0, novel=0, human_irreducible=0, saturated=True (Zero novel actionable objections across 1 consecutive independent passes (pass 3).)

## 4. Irreducible Uncertainties for Human Expert Review
- [FM2_CONTROL_DISCRIMINATION] None on FM2_CONTROL_DISCRIMINATION: both shared negative controls (CTRL_NEG_FALSE_C1_ALPHA_HALF and CTRL_NEG_FALSE_K1_ALPHA_QUARTER) use the exact locked musta_Deff symbol, are explicitly refuted in Section 6, and no helper lemma or claimed theorem in Sections 1-5 is overly strong or inconsistent with them (musta_Gpi fixes alpha = 1, D_rec_small_c_stable_iff requires 2 <= k and alpha > 1 - (1/2)^(k-1) on the distinct D_rec family, and musta_Deff_small_c_limit yields (1/2)^k / alpha consistently with both controls).
- [FM3_VACUITY_AND_TOTALIZATION] None for FM3. All claimed theorems use concrete Rat/Nat types with zero external imports and standard Lean 4 kernel axioms [propext, Classical.choice, Quot.sound]; all hypotheses (alpha > 0, 0 < c <= 1, k >= 1 or k >= 2, eps > 0) are jointly satisfiable on non-trivial witnesses and avoid division-by-zero and Nat subtraction truncation traps.
- [FM5_AXIOM_AND_KERNEL_HYGIENE] None. Pure core Lean 4.36.0 with zero external imports; all claimed theorems and supporting results rely exclusively on standard Lean axioms [propext, Classical.choice, Quot.sound], with zero sorry/admit/unsafe/partial/implemented_by/extern/native_decide/metaprogramming escapes and no SMT scripts.
- [FM1_SPEC_FIDELITY] None on formal specification fidelity: all definitions (musta_D0, musta_r, musta_state, musta_Deff) and theorem signatures (musta_state_closed_form, musta_Deff_closed_form_mul, musta_Deff_closed_form, musta_Deff_closed_form_poly) in proof.lean match the locked specification verbatim, with exact domain/side-condition alignment (nu ≠ 0 only where division by nu occurs in musta_D0, and k = n + 1 ≥ 1 avoiding Nat.sub truncation at k = 0).
- [FM3_VACUITY_AND_TOTALIZATION] None on FM3_VACUITY_AND_TOTALIZATION: all hypotheses in E1_MUSTA_FORCE_CLOSED_FORM (and supporting lemmas) are jointly satisfiable on non-trivial witnesses (e.g., nu = 1/2, n = 1); Nat subtraction (k - 1) in musta_Deff is strictly avoided by parameterizing stage counts as n + 1; all Rat divisions by nu or (1 - musta_r nu) are guarded by nu ≠ 0 (or 0 < nu) and the proved positivity 0 < 1 - musta_r nu; and no custom axioms, sorryAx, native_decide, or hidden typeclasses are present.
- [FM4_BOUNDARY_AND_EDGE_JOINTS] None. All boundary and degenerate cases for E1_MUSTA_FORCE_CLOSED_FORM were audited: (1) musta_state_closed_form holds for all nu : Rat (including nu = 0 and nu = ±1 where r = 0 and 0^0 = 1) and all n : Nat (including n = 0 and n = 1), with 1 - musta_r nu = (1 + nu^2)/2 ≥ 1/2 > 0 everywhere on Rat; (2) musta_Deff_closed_form_mul and musta_Deff_closed_form explicitly require hnu : nu ≠ 0 (excluding Lean's 1/0 = 0 total-division artifact in musta_D0 0) and parameterize k = n + 1 ≥ 1 (excluding the Nat saturating subtraction artifact at k = 0 where 0 - 1 = 0); (3) denominator nu * (1 - musta_r nu) = nu * (1 + nu^2)/2 is strictly nonzero for all nu ≠ 0; (4) quantifier orders and domain restrictions across all supporting lemmas (including k = 1 vs k ≥ 2 transitions and alpha * c = 1 endpoints) are sharp and free of hidden domain gaps or overflow.
- [FM5_AXIOM_AND_KERNEL_HYGIENE] None for FM5: the self-contained proof.lean file contains no imports, custom axioms, sorry/admit, unsafe/partial definitions, implemented_by/extern attributes, metaprogramming escapes, native_decide, or external SMT scripts, and the deterministic lean4_kernel_oracle receipt confirms axioms_used=['propext', 'Classical.choice', 'Quot.sound'] and forbidden_constructs=[].
- [FM3_VACUITY_AND_TOTALIZATION] None for FM3_VACUITY_AND_TOTALIZATION. All five claimed theorems explicitly guard Nat subtraction (`hk : 1 ≤ k`) and division by zero (`hnu : nu ≠ 0` or `0 < c`), are instantiated on non-trivial rational witnesses, use no imports or custom axioms (only `propext`, `Classical.choice`, `Quot.sound`), and preserve the locked specification identically. Note only as a non-blocking observation on an auxiliary sideways theorem outside the claimed result: `musta_zero_cfl_dissipation_complement` (`proof.lean:370-377`) omits `1 ≤ k`, so at `k = 0` Nat subtraction `0 - 1 = 0` evaluates `(1 / 2 : Rat) ^ (k - 1)` to `1` rather than `2^(1 - 0) = 2` in its informal docstring, though its formal equality `0 = 0` still holds and avoids `musta_D0 0`.
- [FM4_BOUNDARY_AND_EDGE_JOINTS] None on FM4. Boundary endpoints (k = 1, k = 2, c = 1, alpha = 1/2, alpha = 2^(-k)), Nat subtraction guards (1 ≤ k for musta_Deff closed form/stability/G_pi, 2 ≤ k for c = 1 refutation where k = 1 would give alpha = 0), nonzero denominator guards (nu ≠ 0, 0 < c, 0 < alpha), quantifier ordering (all outer universal), and algebraic equivalence of c ≤ D_eff ∧ c * D_eff ≤ 1 to |G(theta)| ≤ 1 for c > 0 all check out. Note only that musta_alpha1_stable quantifies over c : Rat (explicitly disclosed in Declared Assumptions); extension of non-strict inequalities to real c ∈ (0, 1] follows from continuity and density of Rat. (Sideways lemma musta_zero_cfl_dissipation_complement omits 1 ≤ k, using Nat subtraction k - 1 on both sides, so it holds formally at k = 0 even though its docstring notation 2^(1-k) only matches (1/2)^(k-1) for k ≥ 1; this is outside the main claimed theorems.)
- [FM5_AXIOM_AND_KERNEL_HYGIENE] None. Pure core Lean 4.36.0 (no imports, no custom declarations beyond the four locked definitions) using only standard axioms [propext, Classical.choice, Quot.sound], zero forbidden constructs (no sorry, admit, axiom, unsafe, implemented_by, extern, native_decide, set_option, or metaprogramming escapes), no SMT scripts, and both negative controls failed kernel verification as expected.

## 5. Compute & Token Accounting
- Total tokens: `0` (prompt=0, candidates=0, thoughts=0)