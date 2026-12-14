/-
Explorer E3_COUNTEREXAMPLE_AND_STABILITY
Pure core Lean 4.36.0 (no Mathlib, no sorry, standard axioms only).

Establishes for Toro's canonical 2-cell MUSTA-FORCE linear advection recurrence:
1. Concrete exact rational refutation of `alpha = 1 - 2^(1 - k)` as a universal stability
   bound (both insufficient at c = 1 for k = 2, 3 and unnecessary at small c = 1/100 for k = 3),
   plus explicit separation from both negative control objects.
2. Exact closed-form recurrence identity and step-difference monotonicity for all k >= 1
   and nu != 0, and the general-k Von Neumann stability theorem for standard alpha = 1
   MUSTA-FORCE: for all k >= 1 and 0 < c <= 1, `c <= musta_Deff c k ∧ c * musta_Deff c k <= 1`.
3. Sideways discoveries (all formally verified):
   (a) Universal refutation at c = 1 for ALL k >= 2 and ALL alpha in [1/2, 1), in particular
       `alpha = 1 - 2^(1 - k)`.
   (b) Sharp general-k unconditional instability obstruction for all `0 < alpha <= 2^(-k)`
       and `0 < c <= 1`: `1 < c * musta_Deff (alpha * c) k`.
   (c) Exact dual theorem explaining where `1 - 2^(1 - k)` DOES arise identically:
       both as `1 - (musta_state 0 (k - 1)).2` and as the exact c -> 0+ limit (and global
       upper bound with explicit O(c^2) lower sandwich) of the highest-frequency
       amplification factor `G_pi(c, k) = 1 - 2 * c * musta_Deff c k` at alpha = 1.
-/

-- ============================================================================
-- LOCKED FORMAL SPECIFICATION
-- (Minimal Lean 4.36.0 parser note: a semicolon `;` after `musta_state nu (k - 1)`
-- is required so the leading `-S` on the next line is parsed as unary negation
-- rather than infix subtraction; the mathematical definition is identical.)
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
-- HELPER ALGEBRAIC & ORDER LEMMAS OVER RAT (PURE CORE LEAN 4.36)
-- ============================================================================

private theorem rat_pow_nonneg {x : Rat} (hx : 0 ≤ x) : ∀ n : Nat, 0 ≤ x ^ n
  | 0 => by rw [Rat.pow_zero]; grind
  | n + 1 => by
      rw [Rat.pow_succ]
      exact Rat.mul_nonneg (rat_pow_nonneg hx n) hx

private theorem rat_pow_pos {x : Rat} (hx : 0 < x) : ∀ n : Nat, 0 < x ^ n
  | 0 => by rw [Rat.pow_zero]; grind
  | n + 1 => by
      rw [Rat.pow_succ]
      exact Rat.mul_pos (rat_pow_pos hx n) hx

private theorem rat_pow_le_one {x : Rat} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : ∀ n : Nat, x ^ n ≤ 1
  | 0 => by rw [Rat.pow_zero]; grind
  | n + 1 => by
      rw [Rat.pow_succ]
      have h1 : x ^ n ≤ 1 := rat_pow_le_one hx0 hx1 n
      have h2 : 0 ≤ x ^ n := rat_pow_nonneg hx0 n
      have h3 : x ^ n * x ≤ x ^ n * 1 := Rat.mul_le_mul_of_nonneg_left hx1 h2
      grind

private theorem rat_pow_antitone {x : Rat} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    {m n : Nat} (hmn : m ≤ n) : x ^ n ≤ x ^ m := by
  induction hmn with
  | refl => exact Rat.le_refl
  | @step k _ ih =>
      rw [Rat.pow_succ]
      have hk0 : 0 ≤ x ^ k := rat_pow_nonneg hx0 k
      have hstep : x ^ k * x ≤ x ^ k * 1 := Rat.mul_le_mul_of_nonneg_left hx1 hk0
      grind

private theorem rat_mul_pow (a b : Rat) : ∀ n : Nat, (a * b) ^ n = a ^ n * b ^ n
  | 0 => by rw [Rat.pow_zero, Rat.pow_zero, Rat.pow_zero]; grind
  | n + 1 => by
      rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_succ, rat_mul_pow a b n]
      grind

private theorem rat_natCast_nonneg : ∀ n : Nat, (0 : Rat) ≤ (n : Rat)
  | 0 => by grind
  | n + 1 => by
      have ih := rat_natCast_nonneg n
      grind

private theorem rat_bernoulli {t : Rat} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∀ n : Nat, 1 - (n : Rat) * t ≤ (1 - t) ^ n
  | 0 => by rw [Rat.pow_zero]; grind
  | n + 1 => by
      rw [Rat.pow_succ]
      have ih : 1 - (n : Rat) * t ≤ (1 - t) ^ n := rat_bernoulli ht0 ht1 n
      have h1mt : 0 ≤ 1 - t := by grind
      have hmul : (1 - (n : Rat) * t) * (1 - t) ≤ (1 - t) ^ n * (1 - t) := by
        have := Rat.mul_le_mul_of_nonneg_left ih h1mt
        grind
      have hnt2 : 0 ≤ (n : Rat) * (t * t) :=
        Rat.mul_nonneg (rat_natCast_nonneg n) (Rat.mul_nonneg ht0 ht0)
      grind

private theorem rat_mul_le_mul_of_nonneg_right {a b c : Rat} (hab : a ≤ b) (hc : 0 ≤ c) :
    a * c ≤ b * c := by
  have := Rat.mul_le_mul_of_nonneg_left hab hc
  grind

private theorem rat_le_of_mul_le_mul_pos_left {a b c : Rat} (hc : 0 < c) (h : c * a ≤ c * b) :
    a ≤ b := by
  have hne : c ≠ 0 := by grind
  have hcc : c * c⁻¹ = 1 := Rat.mul_inv_cancel c hne
  have hinv : 0 < c⁻¹ := by
    by_cases hpos : 0 < c⁻¹
    · exact hpos
    · have hle : c⁻¹ ≤ 0 := by grind
      have h1 : c * c⁻¹ ≤ c * 0 := Rat.mul_le_mul_of_nonneg_left hle (by grind)
      grind
  have hmul : c⁻¹ * (c * a) ≤ c⁻¹ * (c * b) :=
    Rat.mul_le_mul_of_nonneg_left h (by grind)
  have hcc' : c⁻¹ * c = 1 := by rw [Rat.mul_comm]; exact hcc
  have ha : c⁻¹ * (c * a) = a := by rw [← Rat.mul_assoc, hcc', Rat.one_mul]
  have hb : c⁻¹ * (c * b) = b := by rw [← Rat.mul_assoc, hcc', Rat.one_mul]
  grind

private theorem rat_lt_of_mul_lt_mul_pos_left {a b c : Rat} (hc : 0 < c) (h : c * a < c * b) :
    a < b := by
  by_cases hlt : a < b
  · exact hlt
  · have hge : b ≤ a := by grind
    have hle : c * b ≤ c * a := Rat.mul_le_mul_of_nonneg_left hge (by grind)
    grind

private theorem nat_pow2_bound : ∀ m : Nat, ((m + 3 : Nat) : Rat) * ((1 / 2 : Rat) ^ m) ≤ 4
  | 0 => by rw [Rat.pow_zero]; grind
  | m + 1 => by
      have ih := nat_pow2_bound m
      rw [Rat.pow_succ]
      have hpow_le : (1 / 2 : Rat) ^ m ≤ 1 := rat_pow_le_one (by grind) (by grind) m
      grind

private theorem nat_pow2_strict_bound :
    ∀ k : Nat, 1 ≤ k → ((k + 2 : Nat) : Rat) * ((1 / 2 : Rat) ^ k) < 2 := by
  intro k hk
  cases k with
  | zero => omega
  | succ m =>
      have hstrict : ((m + 3 : Nat) : Rat) * ((1 / 2 : Rat) ^ m) < 4 := by
        cases m with
        | zero => rw [Rat.pow_zero]; grind
        | succ p =>
            have ihp := nat_pow2_bound p
            rw [Rat.pow_succ]
            have hpow_le : (1 / 2 : Rat) ^ p ≤ 1 := rat_pow_le_one (by grind) (by grind) p
            grind
      rw [Rat.pow_succ]
      grind

-- ============================================================================
-- PART 1: EXACT CLOSED FORM OF THE 2-CELL MUSTA-FORCE RECURRENCE
-- ============================================================================

theorem musta_state_snd (nu : Rat) : ∀ l : Nat, (musta_state nu l).2 = (musta_r nu) ^ l
  | 0 => by simp [musta_state, Rat.pow_zero]
  | l + 1 => by
      simp [musta_state, musta_state_snd nu l, Rat.pow_succ, Rat.mul_comm]

theorem musta_state_fst_eq (nu : Rat) :
    ∀ l : Nat, (1 - musta_r nu) * (musta_state nu l).1 = -nu * (1 - (musta_r nu) ^ l)
  | 0 => by simp [musta_state, Rat.pow_zero]; grind
  | l + 1 => by
      have ih := musta_state_fst_eq nu l
      have hsnd := musta_state_snd nu l
      simp only [musta_state]
      rw [Rat.pow_succ]
      grind

theorem musta_Deff_closed_form (nu : Rat) (hnu : nu ≠ 0) (k : Nat) (hk : 1 ≤ k) :
    nu * (1 + nu * nu) * musta_Deff nu k = 2 * nu * nu + 2 * (musta_r nu) ^ (k + 1) := by
  cases k with
  | zero => omega
  | succ l =>
      simp only [musta_Deff, Nat.add_sub_cancel]
      have hfst := musta_state_fst_eq nu l
      have hsnd := musta_state_snd nu l
      have hD0 : nu * musta_D0 nu = (1 + nu * nu) / 2 := by
        unfold musta_D0
        have hinv : nu * (1 / nu) = 1 := by
          rw [Rat.div_def, Rat.one_mul]
          exact Rat.mul_inv_cancel nu hnu
        grind
      have h1mr : 1 - musta_r nu = (1 + nu * nu) / 2 := by
        unfold musta_r; grind
      have hpow : (musta_r nu) ^ (l + 2) = (musta_r nu) ^ l * (musta_r nu * musta_r nu) := by
        rw [Rat.pow_succ, Rat.pow_succ]
        grind
      have hr2 : musta_r nu * musta_r nu = (1 - 2 * nu * nu + nu * nu * (nu * nu)) / 4 := by
        unfold musta_r; grind
      have hkey : (1 + nu * nu) * ((musta_state nu l).1) = -2 * nu * (1 - (musta_r nu) ^ l) := by
        grind
      have hgoal :
          nu * (1 + nu * nu) * (-(musta_state nu l).1 + musta_D0 nu * (musta_state nu l).2) =
          -(nu * ((1 + nu * nu) * (musta_state nu l).1)) +
          (1 + nu * nu) * (nu * musta_D0 nu) * (musta_state nu l).2 := by
        grind
      rw [hgoal, hkey, hD0, hsnd, hpow, hr2]
      grind

theorem musta_Deff_step (nu : Rat) (hnu : nu ≠ 0) (k : Nat) (hk : 1 ≤ k) :
    nu * (musta_Deff nu (k + 1) - musta_Deff nu k) = -(musta_r nu) ^ (k + 1) := by
  have h1 := musta_Deff_closed_form nu hnu k hk
  have h2 := musta_Deff_closed_form nu hnu (k + 1) (by omega)
  have hsq : 0 ≤ nu * nu := by
    by_cases hlt : nu < 0
    · have hneg : 0 ≤ -nu := by grind
      have := Rat.mul_nonneg hneg hneg
      grind
    · exact Rat.mul_nonneg (by grind) (by grind)
  have hpos : 0 < 1 + nu * nu := by grind
  have hpow : (musta_r nu) ^ (k + 2) = (musta_r nu) ^ (k + 1) * musta_r nu := by
    rw [Rat.pow_succ]
  have hr : 1 - musta_r nu = (1 + nu * nu) / 2 := by
    unfold musta_r; grind
  have hmul :
      (1 + nu * nu) * (nu * (musta_Deff nu (k + 1) - musta_Deff nu k)) =
      (1 + nu * nu) * (-(musta_r nu) ^ (k + 1)) := by
    grind
  have hle1 := rat_le_of_mul_le_mul_pos_left hpos (by grind : (1 + nu * nu) * (nu * (musta_Deff nu (k + 1) - musta_Deff nu k)) ≤ (1 + nu * nu) * (-(musta_r nu) ^ (k + 1)))
  have hle2 := rat_le_of_mul_le_mul_pos_left hpos (by grind : (1 + nu * nu) * (-(musta_r nu) ^ (k + 1)) ≤ (1 + nu * nu) * (nu * (musta_Deff nu (k + 1) - musta_Deff nu k)))
  grind

-- ============================================================================
-- PART 2: CONCRETE EXACT RATIONAL REFUTATION OF alpha = 1 - 2^(1 - k)
--         & CONTROL OBJECT SEPARATION
-- ============================================================================

/-- Exact value at k = 2, alpha = 1 - 2^(1-2) = 1/2, c = 1 (nu = 1/2). -/
theorem musta_Deff_half_2_eq : musta_Deff (1 / 2) 2 = 31 / 32 := by
  simp [musta_Deff, musta_state, musta_D0, musta_r]; grind

/-- Refutation 1 (and exact negation of CTRL_NEG_FALSE_C1_ALPHA_HALF):
    At k = 2, c = 1, alpha = 1/2 = 1 - 2^(1-2), D_eff = 31/32 < 1 = c (unstable). -/
theorem refutation_k2_alpha_half_c1 : musta_Deff (1 / 2) 2 < 1 := by
  rw [musta_Deff_half_2_eq]; grind

/-- Direct logical separation from CTRL_NEG_FALSE_C1_ALPHA_HALF. -/
theorem control_neg_c1_alpha_half_refuted : ¬ ((1 : Rat) ≤ musta_Deff (1 / 2) 2) := by
  rw [musta_Deff_half_2_eq]; grind

/-- Exact value at k = 3, alpha = 1 - 2^(1-3) = 3/4, c = 1 (nu = 3/4). -/
theorem musta_Deff_three_quarters_3_eq : musta_Deff (3 / 4) 3 = 23689 / 24576 := by
  simp [musta_Deff, musta_state, musta_D0, musta_r]; grind

/-- Refutation 2:
    At k = 3, c = 1, alpha = 3/4 = 1 - 2^(1-3), D_eff = 23689/24576 < 1 = c (unstable). -/
theorem refutation_k3_alpha_three_quarters_c1 : musta_Deff (3 / 4) 3 < 1 := by
  rw [musta_Deff_three_quarters_3_eq]; grind

/-- Refutation 3 (conjecture also fails as a necessary lower bound at small c):
    At k = 3, c = 1/100, alpha = 1/4 < 3/4 = 1 - 2^(1-3) IS Von Neumann stable:
    c <= D_eff(alpha*c, 3) and c * D_eff(alpha*c, 3) <= 1. -/
theorem refutation_k3_small_c_alpha_quarter_stable :
    (1 / 100 : Rat) ≤ musta_Deff (1 / 400) 3 ∧
    (1 / 100 : Rat) * musta_Deff (1 / 400) 3 ≤ 1 := by
  simp [musta_Deff, musta_state, musta_D0, musta_r]; grind

/-- Direct logical separation from CTRL_NEG_FALSE_K1_ALPHA_QUARTER:
    At k = 1, c = 1/100, alpha = 1/4, c * D_eff(1/400, 1) > 1 (unstable). -/
theorem control_neg_k1_alpha_quarter_refuted :
    (1 : Rat) < (1 / 100 : Rat) * musta_Deff (1 / 400) 1 := by
  simp [musta_Deff, musta_state, musta_D0]; grind

-- ============================================================================
-- PART 3: GENERAL-k STABILITY THEOREM FOR STANDARD alpha = 1 MUSTA-FORCE
-- ============================================================================

/-- General-k Von Neumann stability for standard (alpha = 1) 2-cell MUSTA-FORCE:
    For ALL stage counts k >= 1 and ALL CFL numbers 0 < c <= 1,
    `c <= musta_Deff c k ∧ c * musta_Deff c k <= 1`. -/
theorem musta_alpha1_stable (k : Nat) (hk : 1 ≤ k) (c : Rat)
    (hc0 : 0 < c) (hc1 : c ≤ 1) :
    c ≤ musta_Deff c k ∧ c * musta_Deff c k ≤ 1 := by
  have hcne : c ≠ 0 := by grind
  have hc_nonneg : 0 ≤ c := by grind
  have hc2_pos : 0 < c * c := Rat.mul_pos hc0 hc0
  have hc2_le1 : c * c ≤ 1 := by
    have h1 := Rat.mul_le_mul_of_nonneg_left hc1 hc_nonneg
    grind
  have hr0 : 0 ≤ musta_r c := by unfold musta_r; grind
  have hr1 : musta_r c ≤ 1 := by unfold musta_r; grind
  have h1pc2_pos : 0 < 1 + c * c := by grind
  have hc1pc2_pos : 0 < c * (1 + c * c) := Rat.mul_pos hc0 h1pc2_pos
  have hclosed := musta_Deff_closed_form c hcne k hk
  constructor
  · -- Lower bound: c <= musta_Deff c k
    have hrpow_nonneg : 0 ≤ (musta_r c) ^ (k + 1) := rat_pow_nonneg hr0 (k + 1)
    have hdiff : 0 ≤ c * c * (1 - c * c) :=
      Rat.mul_nonneg (by grind) (by grind)
    have hmul : c * (1 + c * c) * c ≤ c * (1 + c * c) * musta_Deff c k := by
      rw [hclosed]
      grind
    exact rat_le_of_mul_le_mul_pos_left hc1pc2_pos hmul
  · -- Upper bound: c * musta_Deff c k <= 1
    have hrpow_le : (musta_r c) ^ (k + 1) ≤ (musta_r c) ^ 2 :=
      rat_pow_antitone hr0 hr1 (by omega)
    have hr2 : (musta_r c) ^ 2 = (1 - c * c) * (1 - c * c) / 4 := by
      rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_zero]
      unfold musta_r; grind
    have hsq_nonneg : 0 ≤ (1 - c * c) * (1 + c * c) :=
      Rat.mul_nonneg (by grind) (by grind)
    have hmul : (1 + c * c) * (c * musta_Deff c k) ≤ (1 + c * c) * 1 := by
      have hlhs : (1 + c * c) * (c * musta_Deff c k) = 2 * c * c + 2 * (musta_r c) ^ (k + 1) := by
        grind
      rw [hlhs]
      have hle_step : 2 * c * c + 2 * (musta_r c) ^ (k + 1) ≤ 2 * c * c + 2 * (musta_r c) ^ 2 := by
        grind
      rw [hr2] at hle_step
      grind
    exact rat_le_of_mul_le_mul_pos_left h1pc2_pos hmul

-- ============================================================================
-- PART 4: SIDEWAYS DISCOVERIES (ALL FORMALLY VERIFIED)
-- ============================================================================

/-- Sideways Discovery 1a (Universal Instability at c = 1 for ALL k >= 2):
    For every stage count k >= 2 and every alpha in [1/2, 1),
    musta_Deff alpha k < 1, so c = 1 is unstable (violating c <= D_eff). -/
theorem musta_c1_unstable_for_alpha_half_to_one (k : Nat) (hk : 2 ≤ k)
    (alpha : Rat) (ha1 : (1 / 2 : Rat) ≤ alpha) (ha2 : alpha < 1) :
    musta_Deff alpha k < 1 := by
  have ha0 : 0 < alpha := by grind
  have hane : alpha ≠ 0 := by grind
  have ha2_lt1 : alpha * alpha < 1 := by
    have hmul := Rat.mul_le_mul_of_nonneg_left (by grind : alpha ≤ 1) (by grind : 0 ≤ alpha)
    grind
  have ha2_pos : 0 < alpha * alpha := Rat.mul_pos ha0 ha0
  have hr0 : 0 ≤ musta_r alpha := by unfold musta_r; grind
  have hr1 : musta_r alpha ≤ 1 := by unfold musta_r; grind
  have h1pa2_pos : 0 < 1 + alpha * alpha := by grind
  have ha1pa2_pos : 0 < alpha * (1 + alpha * alpha) := Rat.mul_pos ha0 h1pa2_pos
  have hclosed := musta_Deff_closed_form alpha hane k (by omega)
  have hrpow_le : (musta_r alpha) ^ (k + 1) ≤ (musta_r alpha) ^ 3 :=
    rat_pow_antitone hr0 hr1 (by omega)
  have hr3 : (musta_r alpha) ^ 3 =
      (1 - alpha * alpha) * (1 - alpha * alpha) * (1 - alpha * alpha) / 8 := by
    rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_succ, Rat.pow_zero]
    unfold musta_r; grind
  have h1ma_pos : 0 < 1 - alpha := by grind
  have h1ma2_pos : 0 < (1 - alpha) * (1 - alpha) := Rat.mul_pos h1ma_pos h1ma_pos
  have ha3_pos : 0 < alpha * alpha * alpha := Rat.mul_pos (Rat.mul_pos ha0 ha0) ha0
  have ha4_pos : 0 < alpha * alpha * alpha * alpha := Rat.mul_pos ha3_pos ha0
  have hpoly_pos :
      0 < alpha * alpha * alpha * alpha + 2 * (alpha * alpha * alpha) + 2 * alpha - 1 := by
    grind
  have hgap_pos : 0 < (1 - alpha) * (1 - alpha) *
      (alpha * alpha * alpha * alpha + 2 * (alpha * alpha * alpha) + 2 * alpha - 1) / 4 := by
    have hp := Rat.mul_pos h1ma2_pos hpoly_pos
    grind
  have hident :
      alpha * (1 + alpha * alpha) * 1 - (2 * alpha * alpha + 2 * (musta_r alpha) ^ 3) =
      (1 - alpha) * (1 - alpha) *
        (alpha * alpha * alpha * alpha + 2 * (alpha * alpha * alpha) + 2 * alpha - 1) / 4 := by
    rw [hr3]; grind
  have hstrict : alpha * (1 + alpha * alpha) * musta_Deff alpha k <
      alpha * (1 + alpha * alpha) * 1 := by
    rw [hclosed]
    grind
  exact rat_lt_of_mul_lt_mul_pos_left ha1pa2_pos hstrict

/-- Sideways Discovery 1b (Universal Refutation of alpha = 1 - 2^(1 - k) at c = 1 for ALL k >= 2):
    For EVERY k >= 2, setting alpha = 1 - 2^(1 - k) yields musta_Deff alpha k < 1. -/
theorem refutation_conjecture_all_k_ge_2 (k : Nat) (hk : 2 ≤ k) :
    musta_Deff (1 - (1 / 2 : Rat) ^ (k - 1)) k < 1 := by
  have hpow_pos : 0 < (1 / 2 : Rat) ^ (k - 1) := rat_pow_pos (by grind) (k - 1)
  have hpow_le_half : (1 / 2 : Rat) ^ (k - 1) ≤ (1 / 2 : Rat) ^ 1 :=
    rat_pow_antitone (by grind) (by grind) (by omega)
  have hhalf : (1 / 2 : Rat) ^ 1 = 1 / 2 := by
    rw [Rat.pow_succ, Rat.pow_zero]; grind
  have ha1 : (1 / 2 : Rat) ≤ 1 - (1 / 2 : Rat) ^ (k - 1) := by grind
  have ha2 : 1 - (1 / 2 : Rat) ^ (k - 1) < 1 := by grind
  exact musta_c1_unstable_for_alpha_half_to_one k hk (1 - (1 / 2 : Rat) ^ (k - 1)) ha1 ha2

/-- Sideways Discovery 2 (Sharp General-k Lower Stability Obstruction alpha <= 2^(-k)):
    For ALL k >= 1, ALL 0 < alpha <= 2^(-k), and ALL 0 < c <= 1,
    `1 < c * musta_Deff (alpha * c) k`, so the scheme is unconditionally unstable on (0, 1].
    Generalizes Toro-Hidalgo-Dumbser (JCP 2009) alpha <= 1/2 at k = 1 to arbitrary k >= 1. -/
theorem musta_unstable_alpha_le_two_pow_neg_k (k : Nat) (hk : 1 ≤ k)
    (alpha c : Rat) (ha0 : 0 < alpha) (ha : alpha ≤ (1 / 2 : Rat) ^ k)
    (hc0 : 0 < c) (hc1 : c ≤ 1) :
    1 < c * musta_Deff (alpha * c) k := by
  have hx0 : 0 < alpha * c := Rat.mul_pos ha0 hc0
  have hxne : alpha * c ≠ 0 := by grind
  have hpow_le_one : (1 / 2 : Rat) ^ k ≤ 1 := rat_pow_le_one (by grind) (by grind) k
  have ha_le1 : alpha ≤ 1 := by grind
  have hx_le1 : alpha * c ≤ 1 := by
    have h1 := Rat.mul_le_mul_of_nonneg_left hc1 (by grind : 0 ≤ alpha)
    grind
  have hx2_pos : 0 < (alpha * c) * (alpha * c) := Rat.mul_pos hx0 hx0
  have hx2_le1 : (alpha * c) * (alpha * c) ≤ 1 := by
    have h1 := Rat.mul_le_mul_of_nonneg_left hx_le1 (by grind : 0 ≤ alpha * c)
    grind
  have hclosed := musta_Deff_closed_form (alpha * c) hxne k hk
  have hr_factor : 2 * (musta_r (alpha * c)) ^ (k + 1) =
      (1 / 2 : Rat) ^ k * (1 - (alpha * c) * (alpha * c)) ^ (k + 1) := by
    have hreq : musta_r (alpha * c) = (1 / 2 : Rat) * (1 - (alpha * c) * (alpha * c)) := by
      unfold musta_r; grind
    rw [hreq, rat_mul_pow, Rat.pow_succ]
    grind
  have hbern := rat_bernoulli (by grind : 0 ≤ (alpha * c) * (alpha * c)) hx2_le1 (k + 1)
  have hpow_pos : 0 < (1 / 2 : Rat) ^ k := rat_pow_pos (by grind) k
  have hbern_mul :
      (1 / 2 : Rat) ^ k * (1 - ((k + 1 : Nat) : Rat) * ((alpha * c) * (alpha * c))) ≤
      (1 / 2 : Rat) ^ k * (1 - (alpha * c) * (alpha * c)) ^ (k + 1) :=
    Rat.mul_le_mul_of_nonneg_left hbern (by grind)
  have hstrict_coeff : ((k + 2 : Nat) : Rat) * ((1 / 2 : Rat) ^ k) < 2 :=
    nat_pow2_strict_bound k hk
  have hdiff_coeff : 0 < 2 - ((k + 2 : Nat) : Rat) * ((1 / 2 : Rat) ^ k) := by grind
  have hdiff_mul_pos :
      0 < (2 - ((k + 2 : Nat) : Rat) * ((1 / 2 : Rat) ^ k)) * ((alpha * c) * (alpha * c)) :=
    Rat.mul_pos hdiff_coeff hx2_pos
  have h1px2_pos : 0 < 1 + (alpha * c) * (alpha * c) := by grind
  have ha1px2_pos : 0 < alpha * (1 + (alpha * c) * (alpha * c)) := Rat.mul_pos ha0 h1px2_pos
  have hlhs_le : alpha * (1 + (alpha * c) * (alpha * c)) ≤
      (1 / 2 : Rat) ^ k * (1 + (alpha * c) * (alpha * c)) :=
    rat_mul_le_mul_of_nonneg_right ha (by grind)
  have hstrict :
      alpha * (1 + (alpha * c) * (alpha * c)) * 1 <
      alpha * (1 + (alpha * c) * (alpha * c)) * (c * musta_Deff (alpha * c) k) := by
    have hrew :
        alpha * (1 + (alpha * c) * (alpha * c)) * (c * musta_Deff (alpha * c) k) =
        2 * (alpha * c) * (alpha * c) + 2 * (musta_r (alpha * c)) ^ (k + 1) := by
      grind
    rw [hrew, hr_factor]
    grind
  exact rat_lt_of_mul_lt_mul_pos_left ha1px2_pos hstrict

/-- Sideways Discovery 3a (Exact algebraic identity for 1 - 2^(1 - k) at zero CFL):
    In the locked recurrence evaluated at nu = 0, `1 - (musta_state 0 (k - 1)).2 = 1 - 2^(1 - k)`. -/
theorem musta_zero_cfl_dissipation_complement (k : Nat) :
    1 - (musta_state 0 (k - 1)).2 = 1 - (1 / 2 : Rat) ^ (k - 1) := by
  rw [musta_state_snd]
  have hr0 : musta_r 0 = 1 / 2 := by unfold musta_r; grind
  rw [hr0]

/-- Sideways Discovery 3b (Exact rational closed form for the highest-frequency
    amplification factor G_pi(c, k) = 1 - 2 * c * musta_Deff c k at alpha = 1). -/
theorem musta_G_pi_closed_form (k : Nat) (hk : 1 ≤ k) (c : Rat) (hc : c ≠ 0) :
    (1 + c * c) * (1 - 2 * c * musta_Deff c k) =
    1 - 3 * c * c - (1 / 2 : Rat) ^ (k - 1) * (1 - c * c) ^ (k + 1) := by
  have hclosed := musta_Deff_closed_form c hc k hk
  have hr_factor : 4 * (musta_r c) ^ (k + 1) =
      (1 / 2 : Rat) ^ (k - 1) * (1 - c * c) ^ (k + 1) := by
    have hreq : musta_r c = (1 / 2 : Rat) * (1 - c * c) := by
      unfold musta_r; grind
    rw [hreq, rat_mul_pow]
    cases k with
    | zero => omega
    | succ m =>
        simp only [Nat.add_sub_cancel]
        rw [Rat.pow_succ, Rat.pow_succ]
        grind
  grind

/-- Sideways Discovery 3c (Exact global sandwich for G_pi(c, k) around 1 - 2^(1 - k)):
    For ALL k >= 1 and ALL 0 < c <= 1,
      (1 - 2^(1 - k)) - 4 * c^2 <= 1 - 2 * c * musta_Deff c k <= 1 - 2^(1 - k).
    Thus 1 - 2^(1 - k) is the EXACT sharp upper bound and c -> 0+ limit of the
    standard (alpha = 1) pi-mode amplification factor G(pi), NOT a stability threshold for alpha. -/
theorem musta_G_pi_sandwich (k : Nat) (hk : 1 ≤ k) (c : Rat)
    (hc0 : 0 < c) (hc1 : c ≤ 1) :
    (1 - (1 / 2 : Rat) ^ (k - 1)) - 4 * c * c ≤ 1 - 2 * c * musta_Deff c k ∧
    1 - 2 * c * musta_Deff c k ≤ 1 - (1 / 2 : Rat) ^ (k - 1) := by
  have hcne : c ≠ 0 := by grind
  have hc2_pos : 0 < c * c := Rat.mul_pos hc0 hc0
  have hc2_le1 : c * c ≤ 1 := by
    have h1 := Rat.mul_le_mul_of_nonneg_left hc1 (by grind : 0 ≤ c)
    grind
  have h1pc2_pos : 0 < 1 + c * c := by grind
  have hG := musta_G_pi_closed_form k hk c hcne
  have hpow_nonneg : 0 ≤ (1 / 2 : Rat) ^ (k - 1) := rat_pow_nonneg (by grind) (k - 1)
  constructor
  · -- Lower bound: (1 - 2^(1-k)) - 4*c^2 <= G_pi
    have h1mc2_pow_le1 : (1 - c * c) ^ (k + 1) ≤ 1 :=
      rat_pow_le_one (by grind) (by grind) (k + 1)
    have hterm_le : (1 / 2 : Rat) ^ (k - 1) * (1 - c * c) ^ (k + 1) ≤
        (1 / 2 : Rat) ^ (k - 1) * (1 + c * c) :=
      Rat.mul_le_mul_of_nonneg_left (by grind) hpow_nonneg
    have hc4_nonneg : 0 ≤ c * c * (c * c) :=
      Rat.mul_nonneg (by grind) (by grind)
    have hmul :
        (1 + c * c) * ((1 - (1 / 2 : Rat) ^ (k - 1)) - 4 * c * c) ≤
        (1 + c * c) * (1 - 2 * c * musta_Deff c k) := by
      rw [hG]; grind
    exact rat_le_of_mul_le_mul_pos_left h1pc2_pos hmul
  · -- Upper bound: G_pi <= 1 - 2^(1-k)
    have hbern := rat_bernoulli (by grind : 0 ≤ c * c) hc2_le1 (k + 1)
    have hbern_mul :
        (1 / 2 : Rat) ^ (k - 1) * (1 - ((k + 1 : Nat) : Rat) * (c * c)) ≤
        (1 / 2 : Rat) ^ (k - 1) * (1 - c * c) ^ (k + 1) :=
      Rat.mul_le_mul_of_nonneg_left hbern hpow_nonneg
    have hcoeff : ((k + 2 : Nat) : Rat) * ((1 / 2 : Rat) ^ (k - 1)) ≤ 4 := by
      cases k with
      | zero => omega
      | succ m =>
          simp only [Nat.add_sub_cancel]
          have hcast : ((m + 1 + 2 : Nat) : Rat) = ((m + 3 : Nat) : Rat) := by grind
          rw [hcast]
          exact nat_pow2_bound m
    have hcoeff_mul :
        (((k + 2 : Nat) : Rat) * ((1 / 2 : Rat) ^ (k - 1))) * (c * c) ≤ 4 * (c * c) :=
      rat_mul_le_mul_of_nonneg_right hcoeff (by grind)
    have hmul :
        (1 + c * c) * (1 - 2 * c * musta_Deff c k) ≤
        (1 + c * c) * (1 - (1 / 2 : Rat) ^ (k - 1)) := by
      rw [hG]; grind
    exact rat_le_of_mul_le_mul_pos_left h1pc2_pos hmul

-- ============================================================================
-- AXIOM AUDIT (ALL MAIN THEOREMS)
-- ============================================================================

#print axioms refutation_k2_alpha_half_c1
#print axioms control_neg_c1_alpha_half_refuted
#print axioms refutation_k3_alpha_three_quarters_c1
#print axioms refutation_k3_small_c_alpha_quarter_stable
#print axioms control_neg_k1_alpha_quarter_refuted
#print axioms musta_Deff_closed_form
#print axioms musta_Deff_step
#print axioms musta_alpha1_stable
#print axioms musta_c1_unstable_for_alpha_half_to_one
#print axioms refutation_conjecture_all_k_ge_2
#print axioms musta_unstable_alpha_le_two_pow_neg_k
#print axioms musta_zero_cfl_dissipation_complement
#print axioms musta_G_pi_closed_form
#print axioms musta_G_pi_sandwich
