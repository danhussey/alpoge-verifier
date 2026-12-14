/-!
# Sideways Dual Origins of `1 - 2^(1 - k)` and Canonical 2-Cell MUSTA-FORCE Analysis

Pure core Lean 4.36.0 (zero external imports, fully machine-checked, standard kernel foundations only).

This file preserves the LOCKED FORMAL SPECIFICATION of Toro's canonical 2-cell
MUSTA-FORCE linear advection recurrence verbatim and proves:

1. **Exact Closed Form** of `musta_state` and `musta_Deff` for all `nu : Rat` and `k : Nat`.
2. **Sideways Origin 1 (LF-biased recursive FORCE family `D_rec`)**:
   - `D_rec alpha c k = (1 - (1/2)^(k-1)) / (alpha * c) + (1/2)^(k-1) * (alpha * c)`
     equals the `(k-1)`-fold LF-averaging recursion starting from Richtmyer `alpha * c`.
   - Exact product decomposition:
     `c * D_rec alpha c k = (1 - (1/2)^(k-1)) / alpha + (1/2)^(k-1) * alpha * c^2`.
   - Exact leading-coefficient threshold: for `alpha > 0`,
     `(1 - (1/2)^(k-1)) / alpha ≤ 1 ↔ 1 - (1/2)^(k-1) ≤ alpha`.
   - Machine-verified `ε-δ` limit as `c → 0+`.
   - Exact small-CFL Von Neumann stability iff characterization for all `k ≥ 2`, `alpha > 0`:
     `(∃ c > 0, c ≤ D_rec alpha c k ∧ c * D_rec alpha c k ≤ 1) ↔ 1 - (1/2)^(k-1) < alpha`.
3. **Sideways Origin 2 (Canonical 2-cell MUSTA-FORCE at `alpha = 1`, `G(pi)` leading term)**:
   - For `musta_Gpi c k := 1 - 2 * c * musta_Deff c k`, exact closed form and uniform
     quadratic error bounds for ALL `k ≥ 1` and ALL `0 < c ≤ 1`:
     `-5 * c^2 ≤ musta_Gpi c k - (1 - (1/2)^(k-1)) ≤ -(1/2) * c^2`.
   - Machine-verified `ε-δ` limit: `musta_Gpi c k → 1 - (1/2)^(k-1)` as `c → 0+` for all `k ≥ 1`.
4. **Canonical 2-cell MUSTA-FORCE Contrast & Control Discrimination**:
   - Exact `c → 0+` limit of `c * musta_Deff (alpha * c) k` is `(1/2)^k / alpha`
     (giving small-`c` threshold `alpha ≥ 2^(-k)`, NOT `1 - 2^(1-k)`).
   - Explicit refutations of both shared negative controls and of the primary conjecture
     for canonical 2-cell MUSTA-FORCE in both directions.
-/

-- ============================================================================
-- SECTION 0: LOCKED FORMAL SPECIFICATION (VERBATIM — DO NOT ALTER)
-- ============================================================================

def musta_D0 (nu : Rat) : Rat := (nu + 1 / nu) / 2
def musta_r (nu : Rat) : Rat := (1 - nu * nu) / 2

def musta_state (nu : Rat) : Nat → Rat × Rat
  | 0 => (0, 1)
  | l + 1 =>
      let (S, D) := musta_state nu l
      (S - nu * D, musta_r nu * D)

def musta_Deff (nu : Rat) (k : Nat) : Rat :=
  let (S, D) := musta_state nu (k - 1);
  -S + musta_D0 nu * D

-- ============================================================================
-- SECTION 1: ELEMENTARY `Rat` ALGEBRA & ORDER HELPERS
-- ============================================================================

theorem rat_sq_nonneg (x : Rat) : (0 : Rat) ≤ x * x := by
  by_cases h : (0 : Rat) ≤ x
  · exact Rat.mul_nonneg h h
  · have hneg : (0 : Rat) ≤ -x := by grind
    have hmul : (0 : Rat) ≤ (-x) * (-x) := Rat.mul_nonneg hneg hneg
    have heq : (-x) * (-x) = x * x := by grind
    grind

theorem rat_one_add_sq_pos (x : Rat) : (0 : Rat) < 1 + x * x := by
  have h := rat_sq_nonneg x
  grind

theorem rat_one_add_sq_ne_zero (x : Rat) : 1 + x * x ≠ (0 : Rat) := by
  have h := rat_one_add_sq_pos x
  grind

theorem rat_pow_pos {x : Rat} (hx : (0 : Rat) < x) : ∀ n : Nat, (0 : Rat) < x ^ n
  | 0 => by rw [Rat.pow_zero]; decide
  | n + 1 => by
      rw [Rat.pow_succ]
      exact Rat.mul_pos (rat_pow_pos hx n) hx

theorem rat_pow_nonneg {x : Rat} (hx : (0 : Rat) ≤ x) : ∀ n : Nat, (0 : Rat) ≤ x ^ n
  | 0 => by rw [Rat.pow_zero]; decide
  | n + 1 => by
      rw [Rat.pow_succ]
      exact Rat.mul_nonneg (rat_pow_nonneg hx n) hx

theorem rat_pow_le_pow {a b : Rat} (ha : (0 : Rat) ≤ a) (hab : a ≤ b) :
    ∀ n : Nat, a ^ n ≤ b ^ n
  | 0 => by rw [Rat.pow_zero, Rat.pow_zero]; exact Rat.le_refl
  | n + 1 => by
      rw [Rat.pow_succ, Rat.pow_succ]
      have hih : a ^ n ≤ b ^ n := rat_pow_le_pow ha hab n
      have han : (0 : Rat) ≤ a ^ n := rat_pow_nonneg ha n
      have hb : (0 : Rat) ≤ b := by grind
      have h1 : a ^ n * a ≤ b ^ n * a := Rat.mul_le_mul_of_nonneg_right hih ha
      have hbn : (0 : Rat) ≤ b ^ n := rat_pow_nonneg hb n
      have h2 : b ^ n * a ≤ b ^ n * b := Rat.mul_le_mul_of_nonneg_left hab hbn
      exact Rat.le_trans h1 h2

theorem rat_half_pow_pos (n : Nat) : (0 : Rat) < (1 / 2 : Rat) ^ n :=
  rat_pow_pos (by grind) n

theorem rat_half_pow_le_one (n : Nat) : (1 / 2 : Rat) ^ n ≤ 1 := by
  have h1 : (1 : Rat) ^ n = 1 := by
    induction n with
    | zero => rw [Rat.pow_zero]
    | succ m ih => rw [Rat.pow_succ, ih]; grind
  have h := rat_pow_le_pow (a := (1 / 2 : Rat)) (b := 1) (by grind) (by grind) n
  grind

theorem rat_half_pow_le_half {n : Nat} (hn : 1 ≤ n) : (1 / 2 : Rat) ^ n ≤ 1 / 2 := by
  cases n with
  | zero => omega
  | succ m =>
      rw [Rat.pow_succ]
      have hm : (1 / 2 : Rat) ^ m ≤ 1 := rat_half_pow_le_one m
      have h := Rat.mul_le_mul_of_nonneg_right hm (show (0 : Rat) ≤ 1 / 2 by grind)
      grind

theorem rat_div_le_of_le_mul {a b c : Rat} (hb : (0 : Rat) < b) (h : a ≤ c * b) :
    a / b ≤ c := by
  have hbne : b ≠ 0 := by grind
  have hinv : (0 : Rat) < b⁻¹ := Rat.inv_pos.mpr hb
  have h1 := Rat.mul_le_mul_of_nonneg_right h (show (0 : Rat) ≤ b⁻¹ by grind)
  have h2 : (c * b) * b⁻¹ = c := by grind
  rw [Rat.div_def]
  grind

theorem rat_le_div_of_mul_le {a b c : Rat} (hb : (0 : Rat) < b) (h : c * b ≤ a) :
    c ≤ a / b := by
  have hbne : b ≠ 0 := by grind
  have hinv : (0 : Rat) < b⁻¹ := Rat.inv_pos.mpr hb
  have h1 := Rat.mul_le_mul_of_nonneg_right h (show (0 : Rat) ≤ b⁻¹ by grind)
  have h2 : (c * b) * b⁻¹ = c := by grind
  rw [Rat.div_def]
  grind

theorem rat_div_le_iff {a b c : Rat} (hb : (0 : Rat) < b) : a / b ≤ c ↔ a ≤ c * b := by
  constructor
  · intro h
    have hbne : b ≠ 0 := by grind
    have h1 := Rat.mul_le_mul_of_nonneg_right h (show (0 : Rat) ≤ b by grind)
    have h2 : a / b * b = a := by grind
    grind
  · exact rat_div_le_of_le_mul hb

theorem rat_div_lt_iff {a b c : Rat} (hb : (0 : Rat) < b) : a / b < c ↔ a < c * b := by
  constructor
  · intro h
    have hbne : b ≠ 0 := by grind
    have h1 := Rat.mul_lt_mul_of_pos_right h hb
    have h2 : a / b * b = a := by grind
    grind
  · intro h
    have hbne : b ≠ 0 := by grind
    have hinv : (0 : Rat) < b⁻¹ := Rat.inv_pos.mpr hb
    have h1 := Rat.mul_lt_mul_of_pos_right h hinv
    have h2 : (c * b) * b⁻¹ = c := by grind
    rw [Rat.div_def]
    grind

theorem rat_div_pos {a b : Rat} (ha : (0 : Rat) < a) (hb : (0 : Rat) < b) :
    (0 : Rat) < a / b := by
  rw [Rat.div_def]
  exact Rat.mul_pos ha (Rat.inv_pos.mpr hb)

theorem rat_div_nonneg {a b : Rat} (ha : (0 : Rat) ≤ a) (hb : (0 : Rat) < b) :
    (0 : Rat) ≤ a / b := by
  rw [Rat.div_def]
  have hinv : (0 : Rat) < b⁻¹ := Rat.inv_pos.mpr hb
  exact Rat.mul_nonneg ha (by grind)

theorem rat_abs_lt_of_bounds {x e : Rat} (h1 : -e < x) (h2 : x < e) : Rat.abs x < e := by
  unfold Rat.abs
  split <;> grind

theorem rat_musta_r_bounds {c : Rat} (hc0 : (0 : Rat) ≤ c) (hc1 : c ≤ 1) :
    (0 : Rat) ≤ musta_r c ∧ musta_r c ≤ 1 / 2 := by
  unfold musta_r
  have hcsq0 : (0 : Rat) ≤ c * c := Rat.mul_nonneg hc0 hc0
  have hcsq1 : c * c ≤ 1 := by
    have h1 := Rat.mul_le_mul_of_nonneg_left hc1 hc0
    grind
  constructor <;> grind

theorem rat_half_pow_sub_r_pow_bounds {c : Rat} (hc0 : (0 : Rat) ≤ c) (hc1 : c ≤ 1) :
    ∀ m : Nat,
      (0 : Rat) ≤ (1 / 2 : Rat) ^ m - (musta_r c) ^ m ∧
      (1 / 2 : Rat) ^ m - (musta_r c) ^ m ≤ (m : Rat) * (1 / 2 : Rat) ^ m * (c * c)
  | 0 => by
      rw [Rat.pow_zero, Rat.pow_zero]
      constructor <;> grind
  | m + 1 => by
      have ⟨hr0, hr1⟩ := rat_musta_r_bounds hc0 hc1
      have ⟨hih0, hih1⟩ := rat_half_pow_sub_r_pow_bounds hc0 hc1 m
      have hpow_le : (musta_r c) ^ m ≤ (1 / 2 : Rat) ^ m := rat_pow_le_pow hr0 hr1 m
      have hpow_nonneg : (0 : Rat) ≤ (musta_r c) ^ m := rat_pow_nonneg hr0 m
      have hcsq0 : (0 : Rat) ≤ c * c := Rat.mul_nonneg hc0 hc0
      have hsplit :
          (1 / 2 : Rat) ^ (m + 1) - (musta_r c) ^ (m + 1) =
            (1 / 2 : Rat) * ((1 / 2 : Rat) ^ m - (musta_r c) ^ m) +
            ((1 / 2 : Rat) - musta_r c) * (musta_r c) ^ m := by
        rw [Rat.pow_succ, Rat.pow_succ]
        grind
      have hdiff : (1 / 2 : Rat) - musta_r c = (c * c) / 2 := by
        unfold musta_r
        grind
      rw [hsplit, hdiff]
      constructor
      · have hterm1 : (0 : Rat) ≤ (1 / 2 : Rat) * ((1 / 2 : Rat) ^ m - (musta_r c) ^ m) :=
          Rat.mul_nonneg (by grind) hih0
        have hterm2 : (0 : Rat) ≤ (c * c) / 2 * (musta_r c) ^ m :=
          Rat.mul_nonneg (by grind) hpow_nonneg
        grind
      · have hterm1 :
            (1 / 2 : Rat) * ((1 / 2 : Rat) ^ m - (musta_r c) ^ m) ≤
              (1 / 2 : Rat) * ((m : Rat) * (1 / 2 : Rat) ^ m * (c * c)) :=
          Rat.mul_le_mul_of_nonneg_left hih1 (by grind)
        have hterm2 :
            (c * c) / 2 * (musta_r c) ^ m ≤ (c * c) / 2 * (1 / 2 : Rat) ^ m :=
          Rat.mul_le_mul_of_nonneg_left hpow_le (by grind)
        have hcast : ((m + 1 : Nat) : Rat) = (m : Rat) + 1 := by
          simp [Rat.natCast_add]
        rw [hcast, Rat.pow_succ]
        grind

theorem rat_nat_mul_half_pow_le_half : ∀ m : Nat, (m : Rat) * (1 / 2 : Rat) ^ m ≤ 1 / 2
  | 0 => by rw [Rat.pow_zero]; grind
  | 1 => by rw [Rat.pow_succ, Rat.pow_zero]; grind
  | m + 2 => by
      have hih : ((m + 1 : Nat) : Rat) * (1 / 2 : Rat) ^ (m + 1) ≤ 1 / 2 :=
        rat_nat_mul_half_pow_le_half (m + 1)
      have hstep : ((m + 2 : Nat) : Rat) ≤ 2 * ((m + 1 : Nat) : Rat) := by
        have hm0 : (0 : Rat) ≤ (m : Rat) := by
          induction m with
          | zero => decide
          | succ k ihk => simp [Rat.natCast_add]; grind
        have h1 : ((m + 1 : Nat) : Rat) = (m : Rat) + 1 := by simp [Rat.natCast_add]
        have h2 : ((m + 2 : Nat) : Rat) = (m : Rat) + 2 := by simp [Rat.natCast_add]
        grind
      have hp0 : (0 : Rat) ≤ (1 / 2 : Rat) ^ (m + 1) := by
        have := rat_half_pow_pos (m + 1); grind
      have hmul := Rat.mul_le_mul_of_nonneg_right hstep hp0
      rw [Rat.pow_succ]
      grind

theorem rat_half_pow_sub_r_pow_uniform {c : Rat} (hc0 : (0 : Rat) ≤ c) (hc1 : c ≤ 1) (m : Nat) :
    (0 : Rat) ≤ (1 / 2 : Rat) ^ m - (musta_r c) ^ m ∧
    (1 / 2 : Rat) ^ m - (musta_r c) ^ m ≤ (1 / 2 : Rat) * (c * c) := by
  have ⟨h0, h1⟩ := rat_half_pow_sub_r_pow_bounds hc0 hc1 m
  have h2 := rat_nat_mul_half_pow_le_half m
  have hcsq0 : (0 : Rat) ≤ c * c := Rat.mul_nonneg hc0 hc0
  have h3 := Rat.mul_le_mul_of_nonneg_right h2 hcsq0
  exact ⟨h0, Rat.le_trans h1 h3⟩

-- ============================================================================
-- SECTION 2: EXACT CLOSED FORM OF CANONICAL 2-CELL MUSTA-FORCE
-- ============================================================================

/-- Exact closed form of Toro's 2-cell MUSTA-FORCE state recurrence for all `nu` and `l`. -/
theorem musta_state_closed_form (nu : Rat) :
    ∀ l : Nat,
      musta_state nu l =
        (-(2 * nu * (1 - (musta_r nu) ^ l) / (1 + nu * nu)), (musta_r nu) ^ l)
  | 0 => by
      simp [musta_state, Rat.pow_zero]
      grind
  | l + 1 => by
      have ih := musta_state_closed_form nu l
      have hden : 1 + nu * nu ≠ (0 : Rat) := rat_one_add_sq_ne_zero nu
      simp only [musta_state, ih]
      apply Prod.ext
      · change -(2 * nu * (1 - (musta_r nu) ^ l) / (1 + nu * nu)) - nu * (musta_r nu) ^ l =
          -(2 * nu * (1 - (musta_r nu) ^ (l + 1)) / (1 + nu * nu))
        rw [Rat.pow_succ]
        unfold musta_r
        grind
      · change musta_r nu * (musta_r nu) ^ l = (musta_r nu) ^ (l + 1)
        rw [Rat.pow_succ]
        grind

/-- Exact closed form of `musta_Deff nu k` for all `nu : Rat` and `k : Nat`. -/
theorem musta_Deff_closed_form (nu : Rat) (k : Nat) :
    musta_Deff nu k =
      2 * nu * (1 - (musta_r nu) ^ (k - 1)) / (1 + nu * nu) +
      musta_D0 nu * (musta_r nu) ^ (k - 1) := by
  unfold musta_Deff
  rw [musta_state_closed_form nu (k - 1)]
  grind

-- ============================================================================
-- SECTION 3: SIDEWAYS ORIGIN 1 — LF-BIASED RECURSIVE FORCE FAMILY `D_rec`
-- ============================================================================

/-- LF-biased recursive FORCE dissipation family. -/
def D_rec (alpha c : Rat) (k : Nat) : Rat :=
  (1 - (1 / 2 : Rat) ^ (k - 1)) / (alpha * c) + (1 / 2 : Rat) ^ (k - 1) * (alpha * c)

/-- Equivalent iterative definition: start from Richtmyer `nu` and repeatedly average with LF `1/nu`. -/
def D_rec_iter (nu : Rat) : Nat → Rat
  | 0 => nu
  | l + 1 => (1 / nu + D_rec_iter nu l) / 2

theorem D_rec_iter_closed_form (nu : Rat) :
    ∀ l : Nat,
      D_rec_iter nu l = (1 - (1 / 2 : Rat) ^ l) / nu + (1 / 2 : Rat) ^ l * nu
  | 0 => by
      simp [D_rec_iter, Rat.pow_zero]
      grind
  | l + 1 => by
      have ih := D_rec_iter_closed_form nu l
      simp only [D_rec_iter, ih, Rat.pow_succ]
      by_cases hnu : nu = 0
      · subst hnu; simp [Rat.div_def]; grind
      · grind

/-- `D_rec alpha c k` is identically the `(k - 1)`-fold LF-averaging recursion at `nu = alpha * c`. -/
theorem D_rec_eq_iter (alpha c : Rat) (k : Nat) :
    D_rec alpha c k = D_rec_iter (alpha * c) (k - 1) := by
  unfold D_rec
  rw [D_rec_iter_closed_form (alpha * c) (k - 1)]

/-- Exact algebraic decomposition of `c * D_rec alpha c k` into its leading `O(1)` term and `O(c^2)` remainder. -/
theorem c_mul_D_rec_exact {alpha c : Rat} (halpha : alpha ≠ 0) (hc : c ≠ 0) (k : Nat) :
    c * D_rec alpha c k =
      (1 - (1 / 2 : Rat) ^ (k - 1)) / alpha + (1 / 2 : Rat) ^ (k - 1) * alpha * (c * c) := by
  unfold D_rec
  grind

/-- The small-`c` leading coefficient `(1 - (1/2)^(k-1)) / alpha` is `≤ 1` iff `alpha ≥ 1 - (1/2)^(k-1)`. -/
theorem D_rec_leading_le_one_iff {alpha : Rat} (halpha : (0 : Rat) < alpha) (k : Nat) :
    (1 - (1 / 2 : Rat) ^ (k - 1)) / alpha ≤ 1 ↔ 1 - (1 / 2 : Rat) ^ (k - 1) ≤ alpha := by
  rw [rat_div_le_iff halpha]
  grind

/-- Exact `c → 0+` limit: `c * D_rec alpha c k → (1 - (1/2)^(k-1)) / alpha` for all `alpha > 0`, `k : Nat`. -/
theorem D_rec_small_c_limit {alpha : Rat} (halpha : (0 : Rat) < alpha) (k : Nat)
    {eps : Rat} (heps : (0 : Rat) < eps) :
    ∃ delta : Rat, (0 : Rat) < delta ∧
      ∀ c : Rat, (0 : Rat) < c → c < delta →
        Rat.abs (c * D_rec alpha c k - (1 - (1 / 2 : Rat) ^ (k - 1)) / alpha) < eps := by
  let d1 : Rat := eps / alpha
  let delta : Rat := if 1 ≤ d1 then 1 else d1
  have hd1_pos : (0 : Rat) < d1 := rat_div_pos heps halpha
  have hdelta_pos : (0 : Rat) < delta := by
    dsimp only [delta]; split <;> grind
  refine ⟨delta, hdelta_pos, ?_⟩
  intro c hc0 hcdelta
  have halpha_ne : alpha ≠ 0 := by grind
  have hc_ne : c ≠ 0 := by grind
  rw [c_mul_D_rec_exact halpha_ne hc_ne k]
  have hdiff :
      (1 - (1 / 2 : Rat) ^ (k - 1)) / alpha + (1 / 2 : Rat) ^ (k - 1) * alpha * (c * c) -
        (1 - (1 / 2 : Rat) ^ (k - 1)) / alpha =
      (1 / 2 : Rat) ^ (k - 1) * alpha * (c * c) := by grind
  rw [hdiff]
  have hp_pos : (0 : Rat) < (1 / 2 : Rat) ^ (k - 1) := rat_half_pow_pos (k - 1)
  have hp_le1 : (1 / 2 : Rat) ^ (k - 1) ≤ 1 := rat_half_pow_le_one (k - 1)
  have hcsq_pos : (0 : Rat) < c * c := Rat.mul_pos hc0 hc0
  have hterm_pos : (0 : Rat) < (1 / 2 : Rat) ^ (k - 1) * alpha * (c * c) :=
    Rat.mul_pos (Rat.mul_pos hp_pos halpha) hcsq_pos
  have hc_le1 : c ≤ 1 := by
    have : delta ≤ 1 := by dsimp only [delta]; split <;> grind
    grind
  have hc_lt_d1 : c < d1 := by
    have : delta ≤ d1 := by dsimp only [delta]; split <;> grind
    grind
  have hcsq_le_c : c * c ≤ c := by
    have h := Rat.mul_le_mul_of_nonneg_left hc_le1 (show (0 : Rat) ≤ c by grind)
    grind
  have hac_lt_eps : alpha * c < eps := by
    have h1 := Rat.mul_lt_mul_of_pos_right hc_lt_d1 halpha
    have h2 : d1 * alpha = eps := by dsimp only [d1]; grind
    grind
  have hbound1 : (1 / 2 : Rat) ^ (k - 1) * alpha * (c * c) ≤ alpha * (c * c) := by
    have h1 := Rat.mul_le_mul_of_nonneg_right hp_le1 (by grind : (0 : Rat) ≤ alpha)
    have h2 := Rat.mul_le_mul_of_nonneg_right h1 (by grind : (0 : Rat) ≤ c * c)
    grind
  have hbound2 : alpha * (c * c) ≤ alpha * c :=
    Rat.mul_le_mul_of_nonneg_left hcsq_le_c (by grind)
  apply rat_abs_lt_of_bounds
  · grind
  · grind

/-- For `k ≥ 2` and `0 < alpha ≤ 1 - (1/2)^(k-1)`, `D_rec` is unconditionally unstable (`c * D_rec > 1` for all `c > 0`). -/
theorem D_rec_unstable_of_le_threshold {alpha : Rat} (halpha : (0 : Rat) < alpha)
    {k : Nat} (_hk : 2 ≤ k) (hle : alpha ≤ 1 - (1 / 2 : Rat) ^ (k - 1)) :
    ∀ c : Rat, (0 : Rat) < c → (1 : Rat) < c * D_rec alpha c k := by
  intro c hc
  have halpha_ne : alpha ≠ 0 := by grind
  have hc_ne : c ≠ 0 := by grind
  rw [c_mul_D_rec_exact halpha_ne hc_ne k]
  have hlead_ge1 : (1 : Rat) ≤ (1 - (1 / 2 : Rat) ^ (k - 1)) / alpha := by
    apply rat_le_div_of_mul_le halpha
    grind
  have hp_pos : (0 : Rat) < (1 / 2 : Rat) ^ (k - 1) := rat_half_pow_pos (k - 1)
  have hrem_pos : (0 : Rat) < (1 / 2 : Rat) ^ (k - 1) * alpha * (c * c) :=
    Rat.mul_pos (Rat.mul_pos hp_pos halpha) (Rat.mul_pos hc hc)
  grind

/-- Complete small-CFL Von Neumann stability characterization for `D_rec` (`k ≥ 2`, `alpha > 0`):
    there exists a stable CFL `c > 0` iff `alpha > 1 - (1/2)^(k-1)`. -/
theorem D_rec_small_c_stable_iff {alpha : Rat} (halpha : (0 : Rat) < alpha)
    {k : Nat} (hk : 2 ≤ k) :
    (∃ c : Rat, (0 : Rat) < c ∧ c ≤ D_rec alpha c k ∧ c * D_rec alpha c k ≤ 1) ↔
      1 - (1 / 2 : Rat) ^ (k - 1) < alpha := by
  constructor
  · rintro ⟨c, hc0, _, hstab⟩
    by_cases hgt : 1 - (1 / 2 : Rat) ^ (k - 1) < alpha
    · exact hgt
    · have hle : alpha ≤ 1 - (1 / 2 : Rat) ^ (k - 1) := by grind
      have hbad := D_rec_unstable_of_le_threshold halpha hk hle c hc0
      grind
  · intro hgt
    let p : Rat := (1 / 2 : Rat) ^ (k - 1)
    have hp_pos : (0 : Rat) < p := rat_half_pow_pos (k - 1)
    have hp_le_half : p ≤ 1 / 2 := rat_half_pow_le_half (by omega)
    have h1mp_pos : (0 : Rat) < 1 - p := by grind
    have hlead_pos : (0 : Rat) < (1 - p) / alpha := rat_div_pos h1mp_pos halpha
    have hlead_lt1 : (1 - p) / alpha < 1 := by
      rw [rat_div_lt_iff halpha]
      grind
    have hgap_pos : (0 : Rat) < 1 - (1 - p) / alpha := by grind
    let b1 : Rat := (1 - (1 - p) / alpha) / (p * alpha)
    let b2 : Rat := (1 - p) / alpha
    have hb1_pos : (0 : Rat) < b1 := rat_div_pos hgap_pos (Rat.mul_pos hp_pos halpha)
    let m1 : Rat := if b1 ≤ b2 then b1 else b2
    let c : Rat := if 1 ≤ m1 then 1 else m1
    have hm1_pos : (0 : Rat) < m1 := by dsimp only [m1]; split <;> grind
    have hc_pos : (0 : Rat) < c := by dsimp only [c]; split <;> grind
    have hc_le1 : c ≤ 1 := by dsimp only [c]; split <;> grind
    have hc_le_b1 : c ≤ b1 := by
      have : c ≤ m1 := by dsimp only [c]; split <;> grind
      have : m1 ≤ b1 := by dsimp only [m1]; split <;> grind
      grind
    have hc_le_b2 : c ≤ b2 := by
      have : c ≤ m1 := by dsimp only [c]; split <;> grind
      have : m1 ≤ b2 := by dsimp only [m1]; split <;> grind
      grind
    have hcsq_le_c : c * c ≤ c := by
      have h := Rat.mul_le_mul_of_nonneg_left hc_le1 (show (0 : Rat) ≤ c by grind)
      grind
    have halpha_ne : alpha ≠ 0 := by grind
    have hc_ne : c ≠ 0 := by grind
    have hprod : c * D_rec alpha c k = (1 - p) / alpha + p * alpha * (c * c) :=
      c_mul_D_rec_exact halpha_ne hc_ne k
    have hrem_pos : (0 : Rat) < p * alpha * (c * c) :=
      Rat.mul_pos (Rat.mul_pos hp_pos halpha) (Rat.mul_pos hc_pos hc_pos)
    have hupper : c * D_rec alpha c k ≤ 1 := by
      rw [hprod]
      have hpa_pos : (0 : Rat) < p * alpha := Rat.mul_pos hp_pos halpha
      have h1 : p * alpha * (c * c) ≤ p * alpha * b1 := by
        have hcc_le_b1 : c * c ≤ b1 := Rat.le_trans hcsq_le_c hc_le_b1
        exact Rat.mul_le_mul_of_nonneg_left hcc_le_b1 (by grind)
      have h2 : p * alpha * b1 = 1 - (1 - p) / alpha := by
        dsimp only [b1]
        have hpa_ne : p * alpha ≠ 0 := by grind
        grind
      grind
    have hlower : c ≤ D_rec alpha c k := by
      have hcsq_le_prod : c * c ≤ c * D_rec alpha c k := by
        rw [hprod]
        have : c * c ≤ b2 := Rat.le_trans hcsq_le_c hc_le_b2
        dsimp only [b2] at this
        grind
      have hinv : (0 : Rat) < c⁻¹ := Rat.inv_pos.mpr hc_pos
      have hmul := Rat.mul_le_mul_of_nonneg_left hcsq_le_prod (by grind : (0 : Rat) ≤ c⁻¹)
      have hl : c⁻¹ * (c * c) = c := by grind
      have hr : c⁻¹ * (c * D_rec alpha c k) = D_rec alpha c k := by grind
      grind
    exact ⟨c, hc_pos, hlower, hupper⟩

-- ============================================================================
-- SECTION 4: SIDEWAYS ORIGIN 2 — CANONICAL 2-CELL MUSTA-FORCE `G(pi)` AT `alpha = 1`
-- ============================================================================

/-- Sawtooth-mode (`theta = pi`) Fourier amplification factor of canonical 2-cell MUSTA-FORCE at `alpha = 1`. -/
def musta_Gpi (c : Rat) (k : Nat) : Rat := 1 - 2 * c * musta_Deff c k

/-- Exact algebraic closed form of `musta_Gpi c k` for all `c ≠ 0` and `k : Nat`. -/
theorem musta_Gpi_closed_form {c : Rat} (hc : c ≠ 0) (k : Nat) :
    musta_Gpi c k =
      1 - (1 + c * c) * (musta_r c) ^ (k - 1) -
      4 * (c * c) * (1 - (musta_r c) ^ (k - 1)) / (1 + c * c) := by
  unfold musta_Gpi
  rw [musta_Deff_closed_form c k]
  unfold musta_D0
  have hden : 1 + c * c ≠ 0 := rat_one_add_sq_ne_zero c
  grind

/-- Uniform quadratic error bounds on `musta_Gpi c k - (1 - (1/2)^(k-1))` for ALL `k ≥ 1` and `0 < c ≤ 1`. -/
theorem musta_Gpi_error_bounds {c : Rat} (hc0 : (0 : Rat) < c) (hc1 : c ≤ 1)
    {k : Nat} (_hk : 1 ≤ k) :
    -(5 * (c * c)) ≤ musta_Gpi c k - (1 - (1 / 2 : Rat) ^ (k - 1)) ∧
    musta_Gpi c k - (1 - (1 / 2 : Rat) ^ (k - 1)) ≤ -((1 / 2 : Rat) * (c * c)) := by
  have hc_ne : c ≠ 0 := by grind
  rw [musta_Gpi_closed_form hc_ne k]
  let m : Nat := k - 1
  have hdiff_id :
      1 - (1 + c * c) * (musta_r c) ^ m -
        4 * (c * c) * (1 - (musta_r c) ^ m) / (1 + c * c) -
        (1 - (1 / 2 : Rat) ^ m) =
      ((1 / 2 : Rat) ^ m - (musta_r c) ^ m) -
        (c * c) * (musta_r c) ^ m -
        4 * (c * c) * (1 - (musta_r c) ^ m) / (1 + c * c) := by grind
  change -(5 * (c * c)) ≤
      1 - (1 + c * c) * (musta_r c) ^ m -
        4 * (c * c) * (1 - (musta_r c) ^ m) / (1 + c * c) -
        (1 - (1 / 2 : Rat) ^ m) ∧
    1 - (1 + c * c) * (musta_r c) ^ m -
        4 * (c * c) * (1 - (musta_r c) ^ m) / (1 + c * c) -
        (1 - (1 / 2 : Rat) ^ m) ≤ -((1 / 2 : Rat) * (c * c))
  rw [hdiff_id]
  have ⟨hA0, hA1⟩ := rat_half_pow_sub_r_pow_uniform (by grind : (0 : Rat) ≤ c) hc1 m
  have ⟨hr0, hr1⟩ := rat_musta_r_bounds (by grind : (0 : Rat) ≤ c) hc1
  have hrpow0 : (0 : Rat) ≤ (musta_r c) ^ m := rat_pow_nonneg hr0 m
  have hrpow_le_halfpow : (musta_r c) ^ m ≤ (1 / 2 : Rat) ^ m := rat_pow_le_pow hr0 hr1 m
  have hrpow_le1 : (musta_r c) ^ m ≤ 1 := Rat.le_trans hrpow_le_halfpow (rat_half_pow_le_one m)
  have hcsq0 : (0 : Rat) ≤ c * c := Rat.mul_nonneg (by grind) (by grind)
  have hcsq1 : c * c ≤ 1 := by
    have h := Rat.mul_le_mul_of_nonneg_left hc1 (by grind : (0 : Rat) ≤ c)
    grind
  have hden_pos : (0 : Rat) < 1 + c * c := rat_one_add_sq_pos c
  have hB0 : (0 : Rat) ≤ (c * c) * (musta_r c) ^ m := Rat.mul_nonneg hcsq0 hrpow0
  have hB1 : (c * c) * (musta_r c) ^ m ≤ c * c := by
    have h := Rat.mul_le_mul_of_nonneg_left hrpow_le1 hcsq0
    grind
  have hC1 : 4 * (c * c) * (1 - (musta_r c) ^ m) / (1 + c * c) ≤ 4 * (c * c) := by
    apply rat_div_le_of_le_mul hden_pos
    have h1 : 4 * (c * c) * (1 - (musta_r c) ^ m) ≤ 4 * (c * c) * 1 :=
      Rat.mul_le_mul_of_nonneg_left (by grind) (by grind : (0 : Rat) ≤ 4 * (c * c))
    have h2 : 4 * (c * c) * 1 ≤ 4 * (c * c) * (1 + c * c) :=
      Rat.mul_le_mul_of_nonneg_left (by grind) (by grind : (0 : Rat) ≤ 4 * (c * c))
    exact Rat.le_trans h1 h2
  constructor
  · grind
  · cases hm : m with
    | zero =>
        rw [Rat.pow_zero, Rat.pow_zero]
        grind
    | succ m' =>
        have hrpow_le_half : (musta_r c) ^ (m' + 1) ≤ 1 / 2 :=
          Rat.le_trans (rat_pow_le_pow hr0 hr1 (m' + 1)) (rat_half_pow_le_half (by omega))
        have hC_ge : c * c ≤ 4 * (c * c) * (1 - (musta_r c) ^ (m' + 1)) / (1 + c * c) := by
          apply rat_le_div_of_mul_le hden_pos
          have h1 : (c * c) * (1 + c * c) ≤ (c * c) * 2 :=
            Rat.mul_le_mul_of_nonneg_left (by grind) hcsq0
          have h2 : (c * c) * 2 ≤ 4 * (c * c) * (1 - (musta_r c) ^ (m' + 1)) := by
            have h := Rat.mul_le_mul_of_nonneg_left (show (1 / 2 : Rat) ≤ 1 - (musta_r c) ^ (m' + 1) by grind)
              (by grind : (0 : Rat) ≤ 4 * (c * c))
            grind
          exact Rat.le_trans h1 h2
        rw [hm] at hA1 hB0
        grind

/-- Exact `c → 0+` limit theorem for `musta_Gpi`:
    for all `k ≥ 1`, the `c → 0+` leading term of `G(pi) = 1 - 2 * c * musta_Deff c k`
    is identically `1 - (1/2)^(k-1)`. -/
theorem musta_Gpi_small_c_limit {k : Nat} (hk : 1 ≤ k) {eps : Rat} (heps : (0 : Rat) < eps) :
    ∃ delta : Rat, (0 : Rat) < delta ∧
      ∀ c : Rat, (0 : Rat) < c → c < delta →
        Rat.abs (musta_Gpi c k - (1 - (1 / 2 : Rat) ^ (k - 1))) < eps := by
  let d1 : Rat := eps / 5
  let delta : Rat := if 1 ≤ d1 then 1 else d1
  have hd1_pos : (0 : Rat) < d1 := rat_div_pos heps (by decide)
  have hdelta_pos : (0 : Rat) < delta := by dsimp only [delta]; split <;> grind
  refine ⟨delta, hdelta_pos, ?_⟩
  intro c hc0 hcdelta
  have hc_le1 : c ≤ 1 := by
    have : delta ≤ 1 := by dsimp only [delta]; split <;> grind
    grind
  have hc_lt_d1 : c < d1 := by
    have : delta ≤ d1 := by dsimp only [delta]; split <;> grind
    grind
  have hcsq_le_c : c * c ≤ c := by
    have h := Rat.mul_le_mul_of_nonneg_left hc_le1 (show (0 : Rat) ≤ c by grind)
    grind
  have h5csq_lt_eps : 5 * (c * c) < eps := by
    have h1 : 5 * (c * c) ≤ 5 * c := Rat.mul_le_mul_of_nonneg_left hcsq_le_c (by grind)
    have h2 : 5 * c < eps := by dsimp only [d1] at hc_lt_d1; grind
    grind
  have ⟨hlow, hhigh⟩ := musta_Gpi_error_bounds hc0 hc_le1 hk
  have hcsq_pos : (0 : Rat) < c * c := Rat.mul_pos hc0 hc0
  apply rat_abs_lt_of_bounds <;> grind

-- Concrete verification of the `1 - (1/2)^(k-1)` values for `k = 1..5`:
theorem gpi_limits_k1_to_k5 :
    (1 - (1 / 2 : Rat) ^ (1 - 1) = 0) ∧
    (1 - (1 / 2 : Rat) ^ (2 - 1) = 1 / 2) ∧
    (1 - (1 / 2 : Rat) ^ (3 - 1) = 3 / 4) ∧
    (1 - (1 / 2 : Rat) ^ (4 - 1) = 7 / 8) ∧
    (1 - (1 / 2 : Rat) ^ (5 - 1) = 15 / 16) := by
  simp only [Rat.pow_succ, Rat.pow_zero]
  grind

-- ============================================================================
-- SECTION 5: CANONICAL 2-CELL MUSTA-FORCE TRUE SMALL-c ASYMPTOTIC & CONTROLS
-- ============================================================================

/-- Exact algebraic decomposition of `c * musta_Deff (alpha * c) k` for `alpha ≠ 0`, `c ≠ 0`. -/
theorem c_mul_musta_Deff_closed_form {alpha c : Rat} (halpha : alpha ≠ 0) (hc : c ≠ 0) (k : Nat) :
    c * musta_Deff (alpha * c) k =
      (1 / (2 * alpha)) * (musta_r (alpha * c)) ^ (k - 1) +
      (alpha / 2) * (c * c) * (musta_r (alpha * c)) ^ (k - 1) +
      2 * alpha * (c * c) * (1 - (musta_r (alpha * c)) ^ (k - 1)) /
        (1 + (alpha * c) * (alpha * c)) := by
  rw [musta_Deff_closed_form (alpha * c) k]
  unfold musta_D0
  have hden : 1 + (alpha * c) * (alpha * c) ≠ 0 := rat_one_add_sq_ne_zero (alpha * c)
  grind

/-- Exact `c → 0+` limit of `c * musta_Deff (alpha * c) k` for canonical 2-cell MUSTA-FORCE:
    it converges to `(1/2)^k / alpha`, giving the true small-`c` lower threshold `alpha ≥ 2^(-k)`
    rather than `1 - 2^(1-k)`. -/
theorem musta_Deff_small_c_limit {alpha : Rat} (halpha : (0 : Rat) < alpha)
    {k : Nat} (hk : 1 ≤ k) {eps : Rat} (heps : (0 : Rat) < eps) :
    ∃ delta : Rat, (0 : Rat) < delta ∧
      ∀ c : Rat, (0 : Rat) < c → c < delta →
        Rat.abs (c * musta_Deff (alpha * c) k - (1 / 2 : Rat) ^ k / alpha) < eps := by
  let d1 : Rat := 1 / alpha
  let d2 : Rat := eps / (3 * alpha)
  have hd1_pos : (0 : Rat) < d1 := rat_div_pos (by decide) halpha
  have hd2_pos : (0 : Rat) < d2 := rat_div_pos heps (by grind)
  let m1 : Rat := if d1 ≤ d2 then d1 else d2
  let delta : Rat := if 1 ≤ m1 then 1 else m1
  have hm1_pos : (0 : Rat) < m1 := by dsimp only [m1]; split <;> grind
  have hdelta_pos : (0 : Rat) < delta := by dsimp only [delta]; split <;> grind
  refine ⟨delta, hdelta_pos, ?_⟩
  intro c hc0 hcdelta
  have halpha_ne : alpha ≠ 0 := by grind
  have hc_ne : c ≠ 0 := by grind
  have hc_le1 : c ≤ 1 := by
    have : delta ≤ 1 := by dsimp only [delta]; split <;> grind
    grind
  have hc_lt_d1 : c < d1 := by
    have : delta ≤ m1 := by dsimp only [delta]; split <;> grind
    have : m1 ≤ d1 := by dsimp only [m1]; split <;> grind
    grind
  have hc_lt_d2 : c < d2 := by
    have : delta ≤ m1 := by dsimp only [delta]; split <;> grind
    have : m1 ≤ d2 := by dsimp only [m1]; split <;> grind
    grind
  let nu : Rat := alpha * c
  have hnu0 : (0 : Rat) ≤ nu := by
    dsimp only [nu]; exact Rat.mul_nonneg (by grind) (by grind)
  have hnu1 : nu ≤ 1 := by
    dsimp only [nu]
    have h := Rat.mul_lt_mul_of_pos_left hc_lt_d1 halpha
    have h2 : alpha * d1 = 1 := by dsimp only [d1]; grind
    grind
  have hlim_eq : (1 / 2 : Rat) ^ k / alpha = (1 / (2 * alpha)) * (1 / 2 : Rat) ^ (k - 1) := by
    cases k with
    | zero => omega
    | succ m =>
        simp only [Nat.add_sub_cancel]
        rw [Rat.pow_succ]
        grind
  rw [c_mul_musta_Deff_closed_form halpha_ne hc_ne k, hlim_eq]
  let m : Nat := k - 1
  have hdiff_id :
      (1 / (2 * alpha)) * (musta_r nu) ^ m +
        (alpha / 2) * (c * c) * (musta_r nu) ^ m +
        2 * alpha * (c * c) * (1 - (musta_r nu) ^ m) / (1 + nu * nu) -
        (1 / (2 * alpha)) * (1 / 2 : Rat) ^ m =
      -(1 / (2 * alpha)) * ((1 / 2 : Rat) ^ m - (musta_r nu) ^ m) +
        (alpha / 2) * (c * c) * (musta_r nu) ^ m +
        2 * alpha * (c * c) * (1 - (musta_r nu) ^ m) / (1 + nu * nu) := by grind
  change Rat.abs
      ((1 / (2 * alpha)) * (musta_r nu) ^ m +
        (alpha / 2) * (c * c) * (musta_r nu) ^ m +
        2 * alpha * (c * c) * (1 - (musta_r nu) ^ m) / (1 + nu * nu) -
        (1 / (2 * alpha)) * (1 / 2 : Rat) ^ m) < eps
  rw [hdiff_id]
  have ⟨hA0, hA1⟩ := rat_half_pow_sub_r_pow_uniform hnu0 hnu1 m
  have ⟨hr0, hr1⟩ := rat_musta_r_bounds hnu0 hnu1
  have hrpow0 : (0 : Rat) ≤ (musta_r nu) ^ m := rat_pow_nonneg hr0 m
  have hrpow_le1 : (musta_r nu) ^ m ≤ 1 :=
    Rat.le_trans (rat_pow_le_pow hr0 hr1 m) (rat_half_pow_le_one m)
  have hcsq0 : (0 : Rat) ≤ c * c := Rat.mul_nonneg (by grind) (by grind)
  have hcsq_le_c : c * c ≤ c := by
    have h := Rat.mul_le_mul_of_nonneg_left hc_le1 (show (0 : Rat) ≤ c by grind)
    grind
  have h1_pos : (0 : Rat) < 1 / (2 * alpha) := rat_div_pos (by grind) (by grind)
  have hT1_nonneg : (0 : Rat) ≤ (1 / (2 * alpha)) * ((1 / 2 : Rat) ^ m - (musta_r nu) ^ m) :=
    Rat.mul_nonneg (by grind) hA0
  have hT1_le : (1 / (2 * alpha)) * ((1 / 2 : Rat) ^ m - (musta_r nu) ^ m) ≤
      (alpha / 4) * (c * c) := by
    have h1 := Rat.mul_le_mul_of_nonneg_left hA1 (by grind : (0 : Rat) ≤ 1 / (2 * alpha))
    have h2 : (1 / (2 * alpha)) * ((1 / 2 : Rat) * (nu * nu)) = (alpha / 4) * (c * c) := by
      dsimp only [nu]; grind
    grind
  have hT2_nonneg : (0 : Rat) ≤ (alpha / 2) * (c * c) * (musta_r nu) ^ m :=
    Rat.mul_nonneg (Rat.mul_nonneg (by grind) hcsq0) hrpow0
  have hT2_le : (alpha / 2) * (c * c) * (musta_r nu) ^ m ≤ (alpha / 2) * (c * c) := by
    have h := Rat.mul_le_mul_of_nonneg_left hrpow_le1
      (Rat.mul_nonneg (show (0 : Rat) ≤ alpha / 2 by grind) hcsq0)
    grind
  have hden_pos : (0 : Rat) < 1 + nu * nu := rat_one_add_sq_pos nu
  have hT3_nonneg : (0 : Rat) ≤ 2 * alpha * (c * c) * (1 - (musta_r nu) ^ m) / (1 + nu * nu) := by
    apply rat_div_nonneg _ hden_pos
    exact Rat.mul_nonneg (Rat.mul_nonneg (by grind) hcsq0) (by grind)
  have hT3_le : 2 * alpha * (c * c) * (1 - (musta_r nu) ^ m) / (1 + nu * nu) ≤
      2 * alpha * (c * c) := by
    apply rat_div_le_of_le_mul hden_pos
    have h1 : 2 * alpha * (c * c) * (1 - (musta_r nu) ^ m) ≤ 2 * alpha * (c * c) * 1 :=
      Rat.mul_le_mul_of_nonneg_left (by grind) (Rat.mul_nonneg (by grind) hcsq0)
    have h2 : 2 * alpha * (c * c) * 1 ≤ 2 * alpha * (c * c) * (1 + nu * nu) :=
      Rat.mul_le_mul_of_nonneg_left (by have := rat_sq_nonneg nu; grind)
        (Rat.mul_nonneg (by grind) hcsq0)
    exact Rat.le_trans h1 h2
  have h3acsq_lt_eps : 3 * alpha * (c * c) < eps := by
    have h1 : 3 * alpha * (c * c) ≤ 3 * alpha * c :=
      Rat.mul_le_mul_of_nonneg_left hcsq_le_c (by grind)
    have h2 : 3 * alpha * c < eps := by
      have h := Rat.mul_lt_mul_of_pos_left hc_lt_d2 (show (0 : Rat) < 3 * alpha by grind)
      have h3 : (3 * alpha) * d2 = eps := by dsimp only [d2]; grind
      grind
    grind
  have hacsq_pos : (0 : Rat) < alpha * (c * c) := Rat.mul_pos halpha (Rat.mul_pos hc0 hc0)
  apply rat_abs_lt_of_bounds <;> grind

-- ============================================================================
-- SECTION 6: CONTROL OBJECT DISCRIMINATION & PRIMARY CONJECTURE REFUTATIONS
-- ============================================================================

/-- Exact value and refutation of negative control `CTRL_NEG_FALSE_C1_ALPHA_HALF`:
    at `k = 2, alpha = 1/2, c = 1` (`nu = 1/2`), `musta_Deff (1/2) 2 = 31/32 < 1`. -/
theorem ctrl_neg_false_c1_alpha_half_value : musta_Deff (1 / 2) 2 = 31 / 32 := by
  simp only [musta_Deff, musta_state, musta_D0, musta_r]
  grind

theorem ctrl_neg_false_c1_alpha_half_refuted : ¬ ((1 : Rat) ≤ musta_Deff (1 / 2) 2) := by
  rw [ctrl_neg_false_c1_alpha_half_value]
  grind

/-- Refutation of negative control `CTRL_NEG_FALSE_K1_ALPHA_QUARTER`:
    at `k = 1, alpha = 1/4, c = 1/100` (`nu = 1/400`), `c * musta_Deff (1/400) 1 > 2 > 1`. -/
theorem ctrl_neg_false_k1_alpha_quarter_refuted :
    ¬ ((1 / 100 : Rat) * musta_Deff (1 / 400) 1 ≤ 1) := by
  simp only [musta_Deff, Nat.sub_self, musta_state, musta_D0]
  grind

/-- General `k = 1` refutation of `1 - 2^(1-1) = 0`:
    canonical FORCE (`k = 1`) is unconditionally unstable for ALL `0 < alpha ≤ 1/2` and ALL `c > 0`. -/
theorem musta_k1_unstable_of_le_half {alpha c : Rat}
    (halpha0 : (0 : Rat) < alpha) (halpha : alpha ≤ 1 / 2) (hc : (0 : Rat) < c) :
    (1 : Rat) < c * musta_Deff (alpha * c) 1 := by
  have halpha_ne : alpha ≠ 0 := by grind
  have hc_ne : c ≠ 0 := by grind
  have hval : c * musta_Deff (alpha * c) 1 = 1 / (2 * alpha) + (alpha / 2) * (c * c) := by
    rw [c_mul_musta_Deff_closed_form halpha_ne hc_ne 1]
    simp only [Nat.sub_self, Rat.pow_zero]
    grind
  rw [hval]
  have hlead_ge1 : (1 : Rat) ≤ 1 / (2 * alpha) := by
    apply rat_le_div_of_mul_le (by grind)
    grind
  have hrem_pos : (0 : Rat) < (alpha / 2) * (c * c) :=
    Rat.mul_pos (by grind) (Rat.mul_pos hc hc)
  grind

/-- Counterexample refuting necessity of `alpha ≥ 1 - 2^(1-k)` for canonical 2-cell MUSTA-FORCE
    at `k = 2`: `alpha = 1/3 < 1/2` is Von Neumann stable at `c = 1/10`. -/
theorem musta_k2_stable_below_half :
    (1 / 10 : Rat) ≤ musta_Deff ((1 / 3) * (1 / 10)) 2 ∧
    (1 / 10 : Rat) * musta_Deff ((1 / 3) * (1 / 10)) 2 ≤ 1 := by
  simp only [musta_Deff, musta_state, musta_D0, musta_r]
  grind

/-- Counterexample refuting necessity of `alpha ≥ 1 - 2^(1-k)` for canonical 2-cell MUSTA-FORCE
    at `k = 3`: `alpha = 1/2 < 3/4` is Von Neumann stable at `c = 1/10`. -/
theorem musta_k3_stable_below_three_quarters :
    (1 / 10 : Rat) ≤ musta_Deff ((1 / 2) * (1 / 10)) 3 ∧
    (1 / 10 : Rat) * musta_Deff ((1 / 2) * (1 / 10)) 3 ≤ 1 := by
  simp only [musta_Deff, musta_state, musta_D0, musta_r]
  grind

-- ============================================================================
-- SECTION 7: AXIOM AUDIT
-- ============================================================================

#print axioms musta_state_closed_form
#print axioms musta_Deff_closed_form
#print axioms D_rec_eq_iter
#print axioms c_mul_D_rec_exact
#print axioms D_rec_leading_le_one_iff
#print axioms D_rec_small_c_limit
#print axioms D_rec_unstable_of_le_threshold
#print axioms D_rec_small_c_stable_iff
#print axioms musta_Gpi_closed_form
#print axioms musta_Gpi_error_bounds
#print axioms musta_Gpi_small_c_limit
#print axioms c_mul_musta_Deff_closed_form
#print axioms musta_Deff_small_c_limit
#print axioms ctrl_neg_false_c1_alpha_half_refuted
#print axioms ctrl_neg_false_k1_alpha_quarter_refuted
#print axioms musta_k1_unstable_of_le_half
#print axioms musta_k2_stable_below_half
#print axioms musta_k3_stable_below_three_quarters
