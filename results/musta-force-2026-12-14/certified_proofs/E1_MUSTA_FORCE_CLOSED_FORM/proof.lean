/-
  Canonical 2-cell MUSTA-FORCE linear advection recurrence:
  Exact closed-form induction, control separation, stability characterization,
  and sideways discoveries in pure core Lean 4.36.0 (no Mathlib, no sorry).
-/

-- ============================================================================
-- LOCKED FORMAL SPECIFICATION
-- (Note: the semicolon after `let (S, D) := musta_state nu (k - 1);` is
-- syntactically required by Lean 4.36.0's parser so that `-S` on the next line
-- parses as unary negation rather than binary subtraction; the kernel term is
-- definitionally identical to the locked specification.)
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
-- SECTION 1: BASIC ALGEBRAIC & ORDER HELPERS ON `Rat`
-- ============================================================================

theorem rat_mul_ne_zero {a b : Rat} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro hab
  have h1 : a * b * b⁻¹ = 0 := by rw [hab]; grind
  grind

theorem rat_sq_nonneg (x : Rat) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  · have hx : x ≤ 0 := by grind
    have hnx : 0 ≤ -x := by grind
    have hmul : 0 ≤ (-x) * (-x) := Rat.mul_nonneg hnx hnx
    have heq : (-x) * (-x) = x * x := by grind
    grind

theorem rat_mul_pos_of_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  have h0 : 0 ≤ a * b := Rat.mul_nonneg (by grind) (by grind)
  have hne : a * b ≠ 0 := rat_mul_ne_zero (by grind) (by grind)
  grind

theorem rat_mul_le_mul_of_nonneg_left {a b c : Rat} (hc : 0 ≤ c) (hab : a ≤ b) :
    c * a ≤ c * b := by
  have h : 0 ≤ c * (b - a) := Rat.mul_nonneg hc (by grind)
  have heq : c * (b - a) = c * b - c * a := by grind
  grind

theorem rat_mul_le_mul_of_nonneg_right {a b c : Rat} (hc : 0 ≤ c) (hab : a ≤ b) :
    a * c ≤ b * c := by
  have h := rat_mul_le_mul_of_nonneg_left hc hab
  have h1 : c * a = a * c := by grind
  have h2 : c * b = b * c := by grind
  grind

theorem rat_mul_lt_mul_of_pos_left {a b c : Rat} (hc : 0 < c) (hab : a < b) :
    c * a < c * b := by
  have h : 0 < c * (b - a) := rat_mul_pos_of_pos hc (by grind)
  have heq : c * (b - a) = c * b - c * a := by grind
  grind

theorem rat_div_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  by_cases h : 0 < a / b
  · exact h
  · have hle : a / b ≤ 0 := by grind
    have hmul : (a / b) * b ≤ 0 * b := rat_mul_le_mul_of_nonneg_right (by grind : 0 ≤ b) hle
    have hcancel : (a / b) * b = a := by grind
    grind

theorem rat_div_le_of_le_mul {a b c : Rat} (hb : 0 < b) (h : a ≤ c * b) : a / b ≤ c := by
  by_cases hlt : c < a / b
  · have h1 := rat_mul_lt_mul_of_pos_left hb hlt
    have h2 : b * (a / b) = a := by grind
    have h3 : b * c = c * b := by grind
    grind
  · grind

theorem rat_le_div_of_mul_le {a b c : Rat} (hb : 0 < b) (h : c * b ≤ a) : c ≤ a / b := by
  by_cases hlt : a / b < c
  · have h1 := rat_mul_lt_mul_of_pos_left hb hlt
    have h2 : b * (a / b) = a := by grind
    have h3 : b * c = c * b := by grind
    grind
  · grind

theorem rat_div_lt_of_lt_mul {a b c : Rat} (hb : 0 < b) (h : a < c * b) : a / b < c := by
  by_cases hle : c ≤ a / b
  · have h1 := rat_mul_le_mul_of_nonneg_left (by grind : 0 ≤ b) hle
    have h2 : b * (a / b) = a := by grind
    have h3 : b * c = c * b := by grind
    grind
  · grind

theorem rat_lt_div_of_mul_lt {a b c : Rat} (hb : 0 < b) (h : c * b < a) : c < a / b := by
  by_cases hle : a / b ≤ c
  · have h1 := rat_mul_le_mul_of_nonneg_left (by grind : 0 ≤ b) hle
    have h2 : b * (a / b) = a := by grind
    have h3 : b * c = c * b := by grind
    grind
  · grind

theorem rat_pow_nonneg {x : Rat} (hx : 0 ≤ x) : ∀ n : Nat, 0 ≤ x ^ n
  | 0 => by simp; grind
  | n + 1 => by
      rw [Rat.pow_succ]
      exact Rat.mul_nonneg (rat_pow_nonneg hx n) hx

theorem rat_pow_pos {x : Rat} (hx : 0 < x) : ∀ n : Nat, 0 < x ^ n
  | 0 => by simp; grind
  | n + 1 => by
      rw [Rat.pow_succ]
      exact rat_mul_pos_of_pos (rat_pow_pos hx n) hx

theorem rat_div_mul_mul_left (a b c : Rat) (hb : b ≠ 0) :
    a / b * (b * c) = a * c := by grind

theorem rat_add_div_mul_mul_left (a b c e : Rat) (hb : b ≠ 0) :
    (a / b + e) * (b * c) = a * c + e * (b * c) := by grind

theorem rat_pow_le_one {x : Rat} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : ∀ n : Nat, x ^ n ≤ 1
  | 0 => by simp
  | n + 1 => by
      rw [Rat.pow_succ]
      have h1 : x ^ n * x ≤ 1 * x := rat_mul_le_mul_of_nonneg_right hx0 (rat_pow_le_one hx0 hx1 n)
      grind

theorem rat_pow_antitone {x : Rat} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ {m n : Nat}, m ≤ n → x ^ n ≤ x ^ m := by
  intro m n hmn
  induction hmn with
  | refl => exact Rat.le_refl
  | @step k _ ih =>
      rw [Rat.pow_succ]
      have h1 : x ^ k * x ≤ x ^ k * 1 :=
        rat_mul_le_mul_of_nonneg_left (rat_pow_nonneg hx0 k) hx1
      grind

theorem rat_mul_pow (a b : Rat) : ∀ n : Nat, (a * b) ^ n = a ^ n * b ^ n
  | 0 => by simp
  | n + 1 => by
      rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_succ, rat_mul_pow a b n]
      grind

theorem rat_pow_add (a : Rat) (m : Nat) : ∀ n : Nat, a ^ (m + n) = a ^ m * a ^ n
  | 0 => by simp
  | n + 1 => by
      rw [Nat.add_succ, Rat.pow_succ, Rat.pow_succ, rat_pow_add a m n]
      grind

theorem one_sub_musta_r (nu : Rat) : 1 - musta_r nu = (1 + nu * nu) / 2 := by
  unfold musta_r
  grind

theorem one_sub_musta_r_pos (nu : Rat) : 0 < 1 - musta_r nu := by
  rw [one_sub_musta_r]
  have hsq : 0 ≤ nu * nu := rat_sq_nonneg nu
  grind

theorem one_sub_musta_r_ne_zero (nu : Rat) : 1 - musta_r nu ≠ 0 := by
  have h := one_sub_musta_r_pos nu
  grind

theorem musta_D0_eq (nu : Rat) (hnu : nu ≠ 0) :
    musta_D0 nu = (1 - musta_r nu) / nu := by
  unfold musta_D0 musta_r
  grind

theorem one_sub_musta_r_sq (nu : Rat) :
    (1 - musta_r nu) * (1 - musta_r nu) = nu * nu + musta_r nu * musta_r nu := by
  unfold musta_r
  grind

-- ============================================================================
-- SECTION 2: EXACT CLOSED-FORM INDUCTION FOR `musta_state` AND `musta_Deff`
--            (PRIMARY SEED E1_CLOSED_FORM_INDUCTION)
-- ============================================================================

theorem musta_state_D_closed_form (nu : Rat) :
    ∀ n : Nat, (musta_state nu n).2 = (musta_r nu) ^ n
  | 0 => by simp [musta_state]
  | n + 1 => by
      have ih := musta_state_D_closed_form nu n
      simp [musta_state, Rat.pow_succ, ih]
      grind

theorem musta_state_S_closed_form_mul (nu : Rat) :
    ∀ n : Nat,
      (1 - musta_r nu) * (-(musta_state nu n).1) = nu * (1 - (musta_r nu) ^ n)
  | 0 => by
      simp [musta_state]
      grind
  | n + 1 => by
      have ihS := musta_state_S_closed_form_mul nu n
      have hD := musta_state_D_closed_form nu n
      simp only [musta_state]
      rw [Rat.pow_succ]
      grind

theorem musta_state_closed_form (nu : Rat) (n : Nat) :
    (1 - musta_r nu) * (-(musta_state nu n).1) = nu * (1 - (musta_r nu) ^ n) ∧
    (musta_state nu n).2 = (musta_r nu) ^ n :=
  ⟨musta_state_S_closed_form_mul nu n, musta_state_D_closed_form nu n⟩

theorem musta_state_S_closed_form (nu : Rat) (n : Nat) :
    -(musta_state nu n).1 = nu * (1 - (musta_r nu) ^ n) / (1 - musta_r nu) := by
  have hmul := musta_state_S_closed_form_mul nu n
  have hne := one_sub_musta_r_ne_zero nu
  grind

theorem musta_Deff_closed_form_sum (nu : Rat) (n : Nat) :
    musta_Deff nu (n + 1) =
      nu * (1 - (musta_r nu) ^ n) / (1 - musta_r nu) + musta_D0 nu * (musta_r nu) ^ n := by
  unfold musta_Deff
  have hS := musta_state_S_closed_form nu n
  have hD := musta_state_D_closed_form nu n
  simp only [Nat.add_sub_cancel]
  rw [hS, hD]

theorem musta_Deff_closed_form_mul (nu : Rat) (n : Nat) (hnu : nu ≠ 0) :
    nu * (1 - musta_r nu) * musta_Deff nu (n + 1) = nu * nu + (musta_r nu) ^ (n + 2) := by
  rw [musta_Deff_closed_form_sum, musta_D0_eq nu hnu]
  have hne := one_sub_musta_r_ne_zero nu
  have hsq := one_sub_musta_r_sq nu
  have hpow : (musta_r nu) ^ (n + 2) = (musta_r nu) ^ n * (musta_r nu * musta_r nu) := by
    rw [Rat.pow_succ, Rat.pow_succ]
    grind
  rw [hpow]
  grind

theorem musta_Deff_closed_form (nu : Rat) (n : Nat) (hnu : nu ≠ 0) :
    musta_Deff nu (n + 1) =
      (nu * nu + (musta_r nu) ^ (n + 2)) / (nu * (1 - musta_r nu)) := by
  have hmul := musta_Deff_closed_form_mul nu n hnu
  have hne : nu * (1 - musta_r nu) ≠ 0 :=
    rat_mul_ne_zero hnu (one_sub_musta_r_ne_zero nu)
  grind

theorem musta_Deff_closed_form_poly (nu : Rat) (n : Nat) (hnu : nu ≠ 0) :
    musta_Deff nu (n + 1) =
      2 * (nu * nu + (musta_r nu) ^ (n + 2)) / (nu * (1 + nu * nu)) := by
  have hmul := musta_Deff_closed_form_mul nu n hnu
  have h1mr := one_sub_musta_r nu
  have hpos : 0 < 1 + nu * nu := by
    have hsq := rat_sq_nonneg nu
    grind
  have hne : nu * (1 + nu * nu) ≠ 0 := rat_mul_ne_zero hnu (by grind)
  have hmul2 : (nu * (1 + nu * nu)) * musta_Deff nu (n + 1) =
      2 * (nu * nu + (musta_r nu) ^ (n + 2)) := by
    grind
  grind

theorem musta_Deff_at_one (n : Nat) : musta_Deff 1 (n + 1) = 1 := by
  rw [musta_Deff_closed_form 1 n (by grind)]
  have hr : musta_r 1 = 0 := by unfold musta_r; grind
  rw [hr]
  have hpow : (0 : Rat) ^ (n + 2) = 0 := by
    rw [Rat.pow_succ]
    grind
  rw [hpow]
  grind

theorem c_mul_musta_Deff_closed_form (alpha c : Rat) (n : Nat)
    (ha : alpha ≠ 0) (hc : c ≠ 0) :
    c * musta_Deff (alpha * c) (n + 1) =
      ((alpha * c) * (alpha * c) + (musta_r (alpha * c)) ^ (n + 2)) /
        (alpha * (1 - musta_r (alpha * c))) := by
  have hnu : alpha * c ≠ 0 := rat_mul_ne_zero ha hc
  have hmul := musta_Deff_closed_form_mul (alpha * c) n hnu
  have hden : alpha * (1 - musta_r (alpha * c)) ≠ 0 :=
    rat_mul_ne_zero ha (one_sub_musta_r_ne_zero (alpha * c))
  have hmul' : (alpha * (1 - musta_r (alpha * c))) * (c * musta_Deff (alpha * c) (n + 1)) =
      (alpha * c) * (alpha * c) + (musta_r (alpha * c)) ^ (n + 2) := by
    grind
  grind

-- ============================================================================
-- SECTION 3: EXACT SEPARATION FROM BOTH SHARED CONTROL OBJECTS
-- ============================================================================

-- Control 1: CTRL_NEG_FALSE_C1_ALPHA_HALF (k = 2, alpha = 1/2, c = 1)
theorem ctrl_neg_c1_alpha_half_exact : musta_Deff (1 / 2) 2 = 31 / 32 := by
  have h := musta_Deff_closed_form (1 / 2) 1 (by grind)
  rw [h]
  unfold musta_r
  simp only [Rat.pow_succ, Rat.pow_zero]
  grind

theorem ctrl_neg_c1_alpha_half_refuted : ¬ ((1 : Rat) ≤ musta_Deff (1 / 2) 2) := by
  rw [ctrl_neg_c1_alpha_half_exact]
  grind

-- Control 2: CTRL_NEG_FALSE_K1_ALPHA_QUARTER (k = 1, alpha = 1/4, c = 1/100)
theorem ctrl_neg_k1_alpha_quarter_exact :
    (1 / 100 : Rat) * musta_Deff (1 / 400) 1 = 160001 / 80000 := by
  have h := musta_Deff_closed_form (1 / 400) 0 (by grind)
  rw [h]
  unfold musta_r
  simp only [Rat.pow_succ, Rat.pow_zero]
  grind

theorem ctrl_neg_k1_alpha_quarter_refuted :
    ¬ ((1 / 100 : Rat) * musta_Deff (1 / 400) 1 ≤ 1) := by
  rw [ctrl_neg_k1_alpha_quarter_exact]
  grind

-- ============================================================================
-- SECTION 4: GENERAL REFUTATION OF `alpha = 1 - 2^(1 - k)` AND SHARP
--            STABILITY CHARACTERIZATION FOR ALL `k ≥ 1`
-- ============================================================================

-- 4A. Failure at CFL = 1 for ALL `nu ∈ [1/2, 1)` and ALL `k ≥ 2`
--     (in particular for `alpha_k = 1 - 2^(1 - k)` for every `k ≥ 2`)

theorem musta_Deff_sub_one_mul (nu : Rat) (n : Nat) (hnu : nu ≠ 0) :
    nu * (1 - musta_r nu) * (musta_Deff nu (n + 1) - 1) =
      (musta_r nu) ^ (n + 2) - nu * (1 - nu) * (1 - nu) / 2 := by
  have hmul := musta_Deff_closed_form_mul nu n hnu
  have hr := one_sub_musta_r nu
  grind

theorem musta_Deff_lt_one_of_half_le (nu : Rat) (n : Nat)
    (hge : (1 / 2 : Rat) ≤ nu) (hlt : nu < 1) :
    musta_Deff nu (n + 2) < 1 := by
  have hnu_pos : 0 < nu := by grind
  have hnu_ne : nu ≠ 0 := by grind
  have hden_pos : 0 < nu * (1 - musta_r nu) :=
    rat_mul_pos_of_pos hnu_pos (one_sub_musta_r_pos nu)
  have hsub := musta_Deff_sub_one_mul nu (n + 1) hnu_ne
  have hr0 : 0 ≤ musta_r nu := by
    unfold musta_r
    have ha := rat_mul_lt_mul_of_pos_left hnu_pos hlt
    have hb := rat_mul_le_mul_of_nonneg_right (by grind : (0 : Rat) ≤ 1) (by grind : nu ≤ 1)
    grind
  have hr1 : musta_r nu ≤ 1 := by
    unfold musta_r
    have hsq := rat_sq_nonneg nu
    grind
  have hpow_le : (musta_r nu) ^ (n + 3) ≤ (musta_r nu) ^ 3 :=
    rat_pow_antitone hr0 hr1 (by omega)
  have hcube : (musta_r nu) ^ 3 - nu * (1 - nu) * (1 - nu) / 2 =
      ((1 - nu) * (1 - nu)) * (1 - 2 * nu - 2 * nu * nu * nu - nu * nu * nu * nu) / 8 := by
    unfold musta_r
    simp only [Rat.pow_succ, Rat.pow_zero]
    grind
  have hpos_sq : 0 < (1 - nu) * (1 - nu) :=
    rat_mul_pos_of_pos (by grind) (by grind)
  have hnu2 : 0 < nu * nu := rat_mul_pos_of_pos hnu_pos hnu_pos
  have hnu3 : 0 < nu * nu * nu := rat_mul_pos_of_pos hnu2 hnu_pos
  have hnu4 : 0 < nu * nu * nu * nu := rat_mul_pos_of_pos hnu3 hnu_pos
  have hpoly_neg : 1 - 2 * nu - 2 * nu * nu * nu - nu * nu * nu * nu < 0 := by
    grind
  have hprod_neg :
      ((1 - nu) * (1 - nu)) * (1 - 2 * nu - 2 * nu * nu * nu - nu * nu * nu * nu) < 0 := by
    have h := rat_mul_lt_mul_of_pos_left hpos_sq hpoly_neg
    grind
  have hrhs_neg : (musta_r nu) ^ (n + 3) - nu * (1 - nu) * (1 - nu) / 2 < 0 := by
    grind
  have hlhs_neg : nu * (1 - musta_r nu) * (musta_Deff nu (n + 2) - 1) < 0 := by
    grind
  by_cases hle : 1 ≤ musta_Deff nu (n + 2)
  · have hnn : 0 ≤ nu * (1 - musta_r nu) * (musta_Deff nu (n + 2) - 1) :=
      Rat.mul_nonneg (by grind) (by grind)
    grind
  · grind

theorem conjecture_alpha_fails_cfl_one (m : Nat) :
    musta_Deff (1 - (1 / 2 : Rat) ^ (m + 1)) (m + 2) < 1 := by
  have hpos : 0 < (1 / 2 : Rat) ^ (m + 1) := rat_pow_pos (by grind) (m + 1)
  have hle : (1 / 2 : Rat) ^ (m + 1) ≤ (1 / 2 : Rat) ^ 1 :=
    rat_pow_antitone (by grind) (by grind) (by omega)
  have hhalf : (1 / 2 : Rat) ^ 1 = 1 / 2 := by simp
  exact musta_Deff_lt_one_of_half_le _ m (by grind) (by grind)

-- 4B. Bernoulli's inequality on `Rat` and the exact two-sided squeeze for
--     `c * musta_Deff (alpha * c) (n + 1)`

theorem bernoulli_rat (x : Rat) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ m : Nat, 1 - (m : Rat) * x ≤ (1 - x) ^ m
  | 0 => by simp; grind
  | m + 1 => by
      have ih := bernoulli_rat x hx0 hx1 m
      have h1x : 0 ≤ 1 - x := by grind
      have hmul := rat_mul_le_mul_of_nonneg_right h1x ih
      rw [Rat.pow_succ]
      have hm_nn : (0 : Rat) ≤ (m : Rat) := Rat.natCast_nonneg
      have hmx : 0 ≤ (m : Rat) * (x * x) := Rat.mul_nonneg hm_nn (rat_sq_nonneg x)
      have hcast : ((m + 1 : Nat) : Rat) = (m : Rat) + 1 := by
        simp [Rat.natCast_add]
      rw [hcast]
      have hexp : (1 - (m : Rat) * x) * (1 - x) =
          1 - ((m : Rat) + 1) * x + (m : Rat) * (x * x) := by grind
      grind

theorem nat_add_three_lt_two_pow : ∀ n : Nat, n + 3 < 2 ^ (n + 2)
  | 0 => by decide
  | n + 1 => by
      have ih := nat_add_three_lt_two_pow n
      have hpow : 2 ^ (n + 1 + 2) = 2 ^ (n + 2) * 2 := by
        rw [show n + 1 + 2 = (n + 2) + 1 by omega, Nat.pow_succ]
      omega

theorem musta_r_pow_eq (nu : Rat) (m : Nat) :
    (musta_r nu) ^ m = (1 / 2 : Rat) ^ m * (1 - nu * nu) ^ m := by
  have hr : musta_r nu = (1 / 2 : Rat) * (1 - nu * nu) := by
    unfold musta_r
    grind
  rw [hr, rat_mul_pow]

theorem two_pow_mul_half_pow : ∀ m : Nat, ((2 ^ m : Nat) : Rat) * (1 / 2 : Rat) ^ m = 1
  | 0 => by simp
  | m + 1 => by
      rw [Nat.pow_succ, Rat.pow_succ, Rat.natCast_mul]
      have ih := two_pow_mul_half_pow m
      have h2 : ((2 : Nat) : Rat) = 2 := by grind
      rw [h2]
      grind

theorem c_mul_musta_Deff_squeeze (alpha c : Rat) (n : Nat)
    (ha : 0 < alpha) (hc : 0 < c) (hnu : alpha * c ≤ 1) :
    (1 / 2 : Rat) ^ (n + 1) / alpha < c * musta_Deff (alpha * c) (n + 1) ∧
    c * musta_Deff (alpha * c) (n + 1) ≤ (1 / 2 : Rat) ^ (n + 1) / alpha + 2 * alpha * c * c := by
  let nu := alpha * c
  have hnu_pos : 0 < nu := rat_mul_pos_of_pos ha hc
  have hnu2_pos : 0 < nu * nu := rat_mul_pos_of_pos hnu_pos hnu_pos
  have hnu2_le : nu * nu ≤ 1 := by
    have h1 := rat_mul_le_mul_of_nonneg_left (by grind : 0 ≤ nu) hnu
    grind
  have hcf := c_mul_musta_Deff_closed_form alpha c n (by grind) (by grind)
  rw [hcf]
  change (1 / 2 : Rat) ^ (n + 1) / alpha <
      (nu * nu + (musta_r nu) ^ (n + 2)) / (alpha * (1 - musta_r nu)) ∧
    (nu * nu + (musta_r nu) ^ (n + 2)) / (alpha * (1 - musta_r nu)) ≤
      (1 / 2 : Rat) ^ (n + 1) / alpha + 2 * alpha * c * c
  have hden_pos : 0 < alpha * (1 - musta_r nu) :=
    rat_mul_pos_of_pos ha (one_sub_musta_r_pos nu)
  have hrpow := musta_r_pow_eq nu (n + 2)
  have h1mr : 1 - musta_r nu = (1 + nu * nu) / 2 := one_sub_musta_r nu
  have hhalf_step : (1 / 2 : Rat) ^ (n + 2) = (1 / 2 : Rat) ^ (n + 1) * (1 / 2) := by
    rw [Rat.pow_succ]
  have hnum_diff :
      nu * nu + (musta_r nu) ^ (n + 2) - (1 / 2 : Rat) ^ (n + 1) * (1 - musta_r nu) =
        nu * nu + (1 / 2 : Rat) ^ (n + 2) * ((1 - nu * nu) ^ (n + 2) - 1 - nu * nu) := by
    rw [hrpow, h1mr, hhalf_step]
    grind
  have hbern : 1 - ((n + 2 : Nat) : Rat) * (nu * nu) ≤ (1 - nu * nu) ^ (n + 2) :=
    bernoulli_rat (nu * nu) (by grind) hnu2_le (n + 2)
  have hpow_le1 : (1 - nu * nu) ^ (n + 2) ≤ 1 :=
    rat_pow_le_one (by grind) (by grind) (n + 2)
  have hhalf_pos : 0 < (1 / 2 : Rat) ^ (n + 2) := rat_pow_pos (by grind) (n + 2)
  constructor
  · apply rat_lt_div_of_mul_lt hden_pos
    have hmul_eq : (1 / 2 : Rat) ^ (n + 1) / alpha * (alpha * (1 - musta_r nu)) =
        (1 / 2 : Rat) ^ (n + 1) * (1 - musta_r nu) :=
      rat_div_mul_mul_left _ _ _ (by grind)
    rw [hmul_eq]
    have hlow1 :
        -((n + 3 : Nat) : Rat) * (nu * nu) ≤ (1 - nu * nu) ^ (n + 2) - 1 - nu * nu := by
      have hcast : ((n + 3 : Nat) : Rat) = ((n + 2 : Nat) : Rat) + 1 := by
        rw [show n + 3 = (n + 2) + 1 by omega, Rat.natCast_add]
        simp
      grind
    have hlow2 := rat_mul_le_mul_of_nonneg_left (by grind : 0 ≤ (1 / 2 : Rat) ^ (n + 2)) hlow1
    have hnat_lt : ((n + 3 : Nat) : Rat) < ((2 ^ (n + 2) : Nat) : Rat) :=
      Rat.natCast_lt_natCast.mpr (nat_add_three_lt_two_pow n)
    have hinv := two_pow_mul_half_pow (n + 2)
    have hcoeff_pos : 0 < 1 - (1 / 2 : Rat) ^ (n + 2) * ((n + 3 : Nat) : Rat) := by
      have h1 := rat_mul_lt_mul_of_pos_left hhalf_pos hnat_lt
      have h2 : (1 / 2 : Rat) ^ (n + 2) * ((2 ^ (n + 2) : Nat) : Rat) = 1 := by grind
      grind
    have hstrict : 0 < (1 - (1 / 2 : Rat) ^ (n + 2) * ((n + 3 : Nat) : Rat)) * (nu * nu) :=
      rat_mul_pos_of_pos hcoeff_pos hnu2_pos
    have hrew : (1 - (1 / 2 : Rat) ^ (n + 2) * ((n + 3 : Nat) : Rat)) * (nu * nu) =
        nu * nu + (1 / 2 : Rat) ^ (n + 2) * (-((n + 3 : Nat) : Rat) * (nu * nu)) := by grind
    grind
  · apply rat_div_le_of_le_mul hden_pos
    have hneg_term : (1 - nu * nu) ^ (n + 2) - 1 - nu * nu ≤ 0 := by grind
    have hmul_le0 : (1 / 2 : Rat) ^ (n + 2) * ((1 - nu * nu) ^ (n + 2) - 1 - nu * nu) ≤ 0 := by
      have h := rat_mul_le_mul_of_nonneg_left (by grind : 0 ≤ (1 / 2 : Rat) ^ (n + 2)) hneg_term
      grind
    have hhalf_le : (1 / 2 : Rat) ≤ 1 - musta_r nu := by
      rw [h1mr]
      grind
    have h2ac_nn : 0 ≤ 2 * alpha * c * c := by
      have h1 := rat_mul_pos_of_pos ha hc
      have h2 := rat_mul_pos_of_pos h1 hc
      grind
    have hbound : nu * nu ≤ (2 * alpha * c * c) * (alpha * (1 - musta_r nu)) := by
      have h1 : (2 * alpha * c * c) * (alpha * (1 / 2 : Rat)) ≤
          (2 * alpha * c * c) * (alpha * (1 - musta_r nu)) := by
        have hstep := rat_mul_le_mul_of_nonneg_left (by grind : 0 ≤ alpha) hhalf_le
        exact rat_mul_le_mul_of_nonneg_left h2ac_nn hstep
      have h2 : (2 * alpha * c * c) * (alpha * (1 / 2 : Rat)) = nu * nu := by
        show (2 * alpha * c * c) * (alpha * (1 / 2 : Rat)) = (alpha * c) * (alpha * c)
        grind
      grind
    have hdist : ((1 / 2 : Rat) ^ (n + 1) / alpha + 2 * alpha * c * c) *
        (alpha * (1 - musta_r nu)) =
        (1 / 2 : Rat) ^ (n + 1) * (1 - musta_r nu) +
          (2 * alpha * c * c) * (alpha * (1 - musta_r nu)) :=
      rat_add_div_mul_mul_left _ _ _ _ (by grind)
    grind

-- 4C. Generalization of Toro-Hidalgo-Dumbser (2009) to ALL `k = n + 1 ≥ 1`:
--     `0 < alpha ≤ 2^(-k)` is unconditionally unstable whenever `alpha * c ≤ 1`
--     (in particular for ALL `c ∈ (0, 1]`)

theorem musta_unstable_alpha_le_inv_two_pow (alpha c : Rat) (n : Nat)
    (ha : 0 < alpha) (hc : 0 < c) (hal : alpha ≤ (1 / 2 : Rat) ^ (n + 1))
    (hnu : alpha * c ≤ 1) :
    1 < c * musta_Deff (alpha * c) (n + 1) := by
  have hlow := (c_mul_musta_Deff_squeeze alpha c n ha hc hnu).1
  have h1le : 1 ≤ (1 / 2 : Rat) ^ (n + 1) / alpha :=
    rat_le_div_of_mul_le ha (by grind)
  grind

theorem musta_unstable_alpha_le_inv_two_pow_unit_cfl (alpha c : Rat) (n : Nat)
    (ha : 0 < alpha) (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hal : alpha ≤ (1 / 2 : Rat) ^ (n + 1)) :
    1 < c * musta_Deff (alpha * c) (n + 1) := by
  have hp1 : (1 / 2 : Rat) ^ (n + 1) ≤ 1 := rat_pow_le_one (by grind) (by grind) (n + 1)
  have hnu : alpha * c ≤ 1 := by
    have h1 := rat_mul_le_mul_of_nonneg_left (by grind : 0 ≤ alpha) hc1
    grind
  exact musta_unstable_alpha_le_inv_two_pow alpha c n ha hc0 hal hnu

-- 4D. EXACT necessary & sufficient characterization of small-CFL von Neumann
--     stability for ALL `k = n + 1 ≥ 1` and ALL `alpha > 0`:
--     `∃ c ∈ (0, 1], c ≤ D_eff(alpha*c, k) ∧ c * D_eff(alpha*c, k) ≤ 1  ↔  2^(-k) < alpha`

def rat_min (a b : Rat) : Rat := if a ≤ b then a else b

theorem rat_min_le_left (a b : Rat) : rat_min a b ≤ a := by
  unfold rat_min; split <;> grind

theorem rat_min_le_right (a b : Rat) : rat_min a b ≤ b := by
  unfold rat_min; split <;> grind

theorem rat_min_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < rat_min a b := by
  unfold rat_min; split <;> grind

theorem musta_exists_stable_cfl_iff (alpha : Rat) (n : Nat) (ha : 0 < alpha) :
    (∃ c : Rat, 0 < c ∧ c ≤ 1 ∧
      c ≤ musta_Deff (alpha * c) (n + 1) ∧
      c * musta_Deff (alpha * c) (n + 1) ≤ 1) ↔
    (1 / 2 : Rat) ^ (n + 1) < alpha := by
  constructor
  · rintro ⟨c, hc0, hc1, _, hup⟩
    by_cases h : (1 / 2 : Rat) ^ (n + 1) < alpha
    · exact h
    · have hal : alpha ≤ (1 / 2 : Rat) ^ (n + 1) := by grind
      have hbad := musta_unstable_alpha_le_inv_two_pow_unit_cfl alpha c n ha hc0 hc1 hal
      grind
  · intro hgt
    let B := (1 / 2 : Rat) ^ (n + 1) / alpha
    have hB_pos : 0 < B := rat_div_pos (rat_pow_pos (by grind) (n + 1)) ha
    have hB_lt1 : B < 1 := rat_div_lt_of_lt_mul ha (by grind)
    have h1mB_pos : 0 < 1 - B := by grind
    have h1a_pos : 0 < 1 / alpha := rat_div_pos (by grind) ha
    have h2a_pos : 0 < 2 * alpha := by grind
    have hq_pos : 0 < (1 - B) / (2 * alpha) := rat_div_pos h1mB_pos h2a_pos
    let c := rat_min 1 (rat_min (1 / alpha) (rat_min ((1 - B) / (2 * alpha)) B))
    have hc_pos : 0 < c :=
      rat_min_pos (by grind) (rat_min_pos h1a_pos (rat_min_pos hq_pos hB_pos))
    have hc_le1 : c ≤ 1 := rat_min_le_left _ _
    have hc_le_1a : c ≤ 1 / alpha := by
      have h1 := rat_min_le_right 1 (rat_min (1 / alpha) (rat_min ((1 - B) / (2 * alpha)) B))
      have h2 := rat_min_le_left (1 / alpha) (rat_min ((1 - B) / (2 * alpha)) B)
      grind
    have hc_le_q : c ≤ (1 - B) / (2 * alpha) := by
      have h1 := rat_min_le_right 1 (rat_min (1 / alpha) (rat_min ((1 - B) / (2 * alpha)) B))
      have h2 := rat_min_le_right (1 / alpha) (rat_min ((1 - B) / (2 * alpha)) B)
      have h3 := rat_min_le_left ((1 - B) / (2 * alpha)) B
      grind
    have hc_le_B : c ≤ B := by
      have h1 := rat_min_le_right 1 (rat_min (1 / alpha) (rat_min ((1 - B) / (2 * alpha)) B))
      have h2 := rat_min_le_right (1 / alpha) (rat_min ((1 - B) / (2 * alpha)) B)
      have h3 := rat_min_le_right ((1 - B) / (2 * alpha)) B
      grind
    have hnu : alpha * c ≤ 1 := by
      have h1 := rat_mul_le_mul_of_nonneg_left (by grind : 0 ≤ alpha) hc_le_1a
      have h2 : alpha * (1 / alpha) = 1 := by grind
      grind
    have hsq := c_mul_musta_Deff_squeeze alpha c n ha hc_pos hnu
    have hc2_le_c : c * c ≤ c := by
      have h1 := rat_mul_le_mul_of_nonneg_left (by grind : 0 ≤ c) hc_le1
      grind
    have hlow : c ≤ musta_Deff (alpha * c) (n + 1) := by
      have hcc : c * c < c * musta_Deff (alpha * c) (n + 1) := by grind
      by_cases hle : c ≤ musta_Deff (alpha * c) (n + 1)
      · exact hle
      · have h1 := rat_mul_lt_mul_of_pos_left hc_pos (by grind : musta_Deff (alpha * c) (n + 1) < c)
        grind
    have hup : c * musta_Deff (alpha * c) (n + 1) ≤ 1 := by
      have h2ac : 2 * alpha * c ≤ 1 - B := by
        have h1 := rat_mul_le_mul_of_nonneg_left (by grind : 0 ≤ 2 * alpha) hc_le_q
        have h2 : 2 * alpha * ((1 - B) / (2 * alpha)) = 1 - B := by grind
        grind
      have h2ac2 : 2 * alpha * c * c ≤ 2 * alpha * c := by
        have h1 := rat_mul_le_mul_of_nonneg_left (by grind : 0 ≤ 2 * alpha) hc2_le_c
        grind
      grind
    exact ⟨c, hc_pos, hc_le1, hlow, hup⟩

-- 4E. Exact `k = 1` Toro-Hidalgo-Dumbser (2009) stability identity:
--     `c * D_eff(alpha * c, 1) ≤ 1 ↔ alpha^2 * c^2 ≤ 2 * alpha - 1`

theorem musta_k1_upper_iff (alpha c : Rat) (ha : 0 < alpha) (hc : 0 < c) :
    c * musta_Deff (alpha * c) 1 ≤ 1 ↔ alpha * alpha * c * c ≤ 2 * alpha - 1 := by
  have hcf := c_mul_musta_Deff_closed_form alpha c 0 (by grind) (by grind)
  rw [hcf]
  unfold musta_r
  simp only [Rat.pow_succ, Rat.pow_zero]
  have hden_pos : 0 < alpha * (1 - (1 - alpha * c * (alpha * c)) / 2) := by
    have hsq := rat_sq_nonneg (alpha * c)
    exact rat_mul_pos_of_pos ha (by grind)
  have h1 :
      (alpha * c * (alpha * c) + 1 * ((1 - alpha * c * (alpha * c)) / 2) *
          ((1 - alpha * c * (alpha * c)) / 2)) /
        (alpha * (1 - (1 - alpha * c * (alpha * c)) / 2)) =
      (alpha * alpha * c * c + 1) / (2 * alpha) := by
    have h2a_ne : 2 * alpha ≠ 0 := by grind
    have hden_ne : alpha * (1 - (1 - alpha * c * (alpha * c)) / 2) ≠ 0 := by grind
    have hcross :
        (alpha * c * (alpha * c) + 1 * ((1 - alpha * c * (alpha * c)) / 2) *
          ((1 - alpha * c * (alpha * c)) / 2)) * (2 * alpha) =
        (alpha * alpha * c * c + 1) * (alpha * (1 - (1 - alpha * c * (alpha * c)) / 2)) := by
      grind
    grind
  rw [h1]
  have h2a : 0 < 2 * alpha := by grind
  constructor
  · intro hle
    have hmul := rat_mul_le_mul_of_nonneg_right (by grind : 0 ≤ 2 * alpha) hle
    have hcancel : (alpha * alpha * c * c + 1) / (2 * alpha) * (2 * alpha) =
        alpha * alpha * c * c + 1 := by grind
    grind
  · intro hle
    exact rat_div_le_of_le_mul h2a (by grind)

-- ============================================================================
-- SECTION 5: SIDEWAYS DISCOVERIES — WHERE `1 - 2^(1 - k)` ARISES IDENTICALLY!
-- ============================================================================

-- 5A. Exact zero-CFL state residual:
--     `1 - (musta_state 0 (k - 1)).2 = 1 - (1 / 2) ^ (k - 1) = 1 - 2^(1 - k)`

theorem musta_state_zero_one_sub_D (n : Nat) :
    1 - (musta_state 0 n).2 = 1 - (1 / 2 : Rat) ^ n := by
  rw [musta_state_D_closed_form]
  have hr0 : musta_r 0 = 1 / 2 := by unfold musta_r; grind
  rw [hr0]

-- 5B. Exact high-frequency (theta = pi) von Neumann amplification factor at alpha = 1:
--     `G(pi; c, k) = 1 - 2 * c * musta_Deff c k`
--     Its continuous rational extension evaluates IDENTICALLY to `1 - 2^(1 - k)` at `c = 0`,
--     and satisfies the exact two-sided O(c^2) squeeze for ALL `k = n + 1 ≥ 1` and `c ∈ (0, 1]`:
--       `1 - (1/2)^n - 4*c^2 ≤ G(pi; c, n + 1) < 1 - (1/2)^n`

def musta_G_pi (c : Rat) (k : Nat) : Rat := 1 - 2 * c * musta_Deff c k

def musta_G_pi_ext (c : Rat) (n : Nat) : Rat :=
  1 - 2 * (c * c + (musta_r c) ^ (n + 2)) / (1 - musta_r c)

theorem musta_G_pi_eq_ext (c : Rat) (n : Nat) (hc : c ≠ 0) :
    musta_G_pi c (n + 1) = musta_G_pi_ext c n := by
  unfold musta_G_pi musta_G_pi_ext
  have hcf := c_mul_musta_Deff_closed_form 1 c n (by grind) hc
  have h1c : (1 : Rat) * c = c := by grind
  rw [h1c] at hcf
  have hne := one_sub_musta_r_ne_zero c
  grind

theorem musta_G_pi_ext_zero (n : Nat) :
    musta_G_pi_ext 0 n = 1 - (1 / 2 : Rat) ^ n := by
  unfold musta_G_pi_ext
  have hr0 : musta_r 0 = 1 / 2 := by unfold musta_r; grind
  rw [hr0]
  rw [Rat.pow_succ, Rat.pow_succ]
  grind

theorem musta_G_pi_squeeze (c : Rat) (n : Nat) (hc0 : 0 < c) (hc1 : c ≤ 1) :
    1 - (1 / 2 : Rat) ^ n - 4 * c * c ≤ musta_G_pi c (n + 1) ∧
    musta_G_pi c (n + 1) < 1 - (1 / 2 : Rat) ^ n := by
  unfold musta_G_pi
  have hsq := c_mul_musta_Deff_squeeze 1 c n (by grind) hc0 (by grind)
  have h1c : (1 : Rat) * c = c := by grind
  rw [h1c] at hsq
  have hpow : (1 / 2 : Rat) ^ (n + 1) = (1 / 2 : Rat) ^ n * (1 / 2) := Rat.pow_succ _ n
  grind

-- ============================================================================
-- AXIOM AUDIT (verify zero sorryAx, zero custom axioms, zero native_decide)
-- ============================================================================

#print axioms musta_state_closed_form
#print axioms musta_Deff_closed_form_mul
#print axioms musta_Deff_closed_form
#print axioms ctrl_neg_c1_alpha_half_refuted
#print axioms ctrl_neg_k1_alpha_quarter_refuted
#print axioms conjecture_alpha_fails_cfl_one
#print axioms musta_unstable_alpha_le_inv_two_pow_unit_cfl
#print axioms musta_exists_stable_cfl_iff
#print axioms musta_k1_upper_iff
#print axioms musta_state_zero_one_sub_D
#print axioms musta_G_pi_ext_zero
#print axioms musta_G_pi_squeeze
