/-
  Statement-only independent re-derivation for:
  E2_SIDEWAYS_DUAL_AND_GPI_MAIN
  "Two Exact Sideways Origins of 1 - 2^(1 - k):
   LF-Biased Recursive FORCE Threshold and Canonical 2-Cell MUSTA-FORCE G(pi) Limit"

  Pure core Lean 4.36.0 (zero external imports).
-/

-- ============================================================================
-- LOCKED CONTEXT SPEC (preserved verbatim)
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
-- RECONSTRUCTED DEFINITIONS (not provided in LOCKED CONTEXT SPEC)
-- ============================================================================

/-- LF-biased recursive FORCE effective viscosity:
    starts at Lax-Wendroff viscosity `nu = alpha * c` for k = 1 (0 steps)
    and recursively averages with Lax-Friedrichs viscosity `1 / (alpha * c)`.
    Note: at k = 2 this matches `musta_D0 (alpha * c) = (nu + 1 / nu) / 2`. -/
def D_rec_iter (alpha c : Rat) : Nat → Rat
  | 0 => alpha * c
  | l + 1 => (D_rec_iter alpha c l + 1 / (alpha * c)) / 2

def D_rec (alpha c : Rat) (k : Nat) : Rat :=
  D_rec_iter alpha c (k - 1)

/-- Canonical 2-cell MUSTA-FORCE Nyquist amplification factor G(pi) at alpha = 1 (nu = c):
    for a 3-point scheme with viscosity `D_eff`, G(theta) = 1 - i c sin(theta) - c D_eff (1 - cos(theta)),
    so G(pi) = 1 - 2 * c * musta_Deff c k. -/
def musta_Gpi (c : Rat) (k : Nat) : Rat :=
  1 - 2 * c * musta_Deff c k

-- ============================================================================
-- BASIC RATIONAL ARITHMETIC HELPERS (core Lean 4.36.0 only)
-- ============================================================================

private theorem rat_mul_div_cancel_left {a b : Rat} (ha : a ≠ 0) : a * (b / a) = b := by
  rw [Rat.div_def, ← Rat.mul_assoc, Rat.mul_comm a b, Rat.mul_assoc, Rat.mul_inv_cancel a ha,
    Rat.mul_one]

private theorem rat_div_mul_cancel {a b : Rat} (hb : b ≠ 0) : (a / b) * b = a := by
  rw [Rat.mul_comm, rat_mul_div_cancel_left hb]

private theorem rat_div_pos {a b : Rat} (ha : (0 : Rat) < a) (hb : (0 : Rat) < b) :
    (0 : Rat) < a / b := by
  rw [Rat.div_def]
  exact Rat.mul_pos ha (Rat.inv_pos.mpr hb)

private theorem rat_div_le_iff_le_mul {a b c : Rat} (hb : (0 : Rat) < b) :
    a / b ≤ c ↔ a ≤ c * b := by
  have hb0 : b ≠ 0 := Rat.ne_of_gt hb
  constructor
  · intro h
    have h1 := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hb)
    rwa [rat_div_mul_cancel hb0] at h1
  · intro h
    have hinv : (0 : Rat) ≤ b⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr hb)
    have h1 := Rat.mul_le_mul_of_nonneg_right h hinv
    rw [Rat.mul_assoc, Rat.mul_inv_cancel b hb0, Rat.mul_one] at h1
    rwa [Rat.div_def]

private theorem rat_div_lt_iff_lt_mul {a b c : Rat} (hb : (0 : Rat) < b) :
    a / b < c ↔ a < c * b := by
  have hb0 : b ≠ 0 := Rat.ne_of_gt hb
  constructor
  · intro h
    have h1 := Rat.mul_lt_mul_of_pos_right h hb
    rwa [rat_div_mul_cancel hb0] at h1
  · intro h
    have hinv : (0 : Rat) < b⁻¹ := Rat.inv_pos.mpr hb
    have h1 := Rat.mul_lt_mul_of_pos_right h hinv
    rw [Rat.mul_assoc, Rat.mul_inv_cancel b hb0, Rat.mul_one] at h1
    rwa [Rat.div_def]

private theorem rat_le_of_mul_le_mul_left {a b c : Rat} (hc : (0 : Rat) < c)
    (h : c * a ≤ c * b) : a ≤ b := by
  have hc0 : c ≠ 0 := Rat.ne_of_gt hc
  have hinv : (0 : Rat) ≤ c⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr hc)
  have h1 := Rat.mul_le_mul_of_nonneg_left h hinv
  rw [← Rat.mul_assoc, ← Rat.mul_assoc, Rat.mul_comm c⁻¹ c, Rat.mul_inv_cancel c hc0,
    Rat.one_mul, Rat.one_mul] at h1
  exact h1

private theorem rat_pow_le_pow_left {a b : Rat} (ha : (0 : Rat) ≤ a) (hab : a ≤ b) :
    ∀ n : Nat, a ^ n ≤ b ^ n
  | 0 => by grind
  | n + 1 => by
    rw [Rat.pow_succ, Rat.pow_succ]
    have hb : (0 : Rat) ≤ b := Rat.le_trans ha hab
    have h1 : a ^ n * a ≤ b ^ n * a :=
      Rat.mul_le_mul_of_nonneg_right (rat_pow_le_pow_left ha hab n) ha
    have h2 : b ^ n * a ≤ b ^ n * b :=
      Rat.mul_le_mul_of_nonneg_left hab (Rat.pow_nonneg hb)
    exact Rat.le_trans h1 h2

private theorem half_pow_le_one (n : Nat) : (1 / 2 : Rat) ^ n ≤ 1 := by
  have h1 : (1 : Rat) ^ n = 1 := by
    induction n with
    | zero => exact Rat.pow_zero 1
    | succ m ih => rw [Rat.pow_succ, ih]; grind
  have h := rat_pow_le_pow_left (a := (1 / 2 : Rat)) (b := 1) (by grind) (by grind) n
  rwa [h1] at h

private theorem half_pow_le_half_of_pos {n : Nat} (hn : 1 ≤ n) :
    (1 / 2 : Rat) ^ n ≤ 1 / 2 := by
  have ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [hm, Rat.pow_succ]
  have h := Rat.mul_le_mul_of_nonneg_right (half_pow_le_one m) (c := (1 / 2 : Rat)) (by grind)
  grind

private theorem rat_mul_pow (a b : Rat) : ∀ n : Nat, (a * b) ^ n = a ^ n * b ^ n
  | 0 => by rw [Rat.pow_zero, Rat.pow_zero, Rat.pow_zero]; grind
  | n + 1 => by
    rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_succ, rat_mul_pow a b n]
    grind

private theorem rat_bernoulli {x : Rat} (hx0 : (0 : Rat) ≤ x) (hx1 : x ≤ 1) :
    ∀ n : Nat, 1 - (n : Rat) * x ≤ (1 - x) ^ n
  | 0 => by
    rw [Rat.pow_zero]
    have h0 : ((0 : Nat) : Rat) = 0 := rfl
    rw [h0]; grind
  | n + 1 => by
    rw [Rat.pow_succ]
    have ih := rat_bernoulli hx0 hx1 n
    have h1x : (0 : Rat) ≤ 1 - x := by grind
    have hmul := Rat.mul_le_mul_of_nonneg_right ih h1x
    have hn0 : (0 : Rat) ≤ (n : Rat) := by
      have : (0 : Int) ≤ (n : Int) := Int.natCast_nonneg n
      exact Rat.intCast_le_intCast.mpr this
    have hxx : (0 : Rat) ≤ x * x := Rat.mul_nonneg hx0 hx0
    have hnx2 : (0 : Rat) ≤ (n : Rat) * (x * x) := Rat.mul_nonneg hn0 hxx
    have hcast : ((n + 1 : Nat) : Rat) = (n : Rat) + 1 := by
      rw [← Rat.intCast_natCast, ← Rat.intCast_natCast]
      have : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
      rw [this, Rat.intCast_add]
      rfl
    rw [hcast]
    have hexp : 1 - ((n : Rat) + 1) * x ≤ (1 - (n : Rat) * x) * (1 - x) := by grind
    exact Rat.le_trans hexp hmul

private theorem nat_plus_three_mul_half_pow_le_three :
    ∀ m : Nat, ((m : Rat) + 3) * (1 / 2 : Rat) ^ m ≤ 3
  | 0 => by
    rw [Rat.pow_zero]
    have h0 : ((0 : Nat) : Rat) = 0 := rfl
    rw [h0]; grind
  | m + 1 => by
    have ih := nat_plus_three_mul_half_pow_le_three m
    have hp : (1 / 2 : Rat) ^ m ≤ 1 := half_pow_le_one m
    have hcast : ((m + 1 : Nat) : Rat) = (m : Rat) + 1 := by
      rw [← Rat.intCast_natCast, ← Rat.intCast_natCast]
      have : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
      rw [this, Rat.intCast_add]
      rfl
    rw [hcast, Rat.pow_succ]
    grind

-- ============================================================================
-- PART 1: LF-BIASED RECURSIVE FORCE THRESHOLD THEOREMS
-- ============================================================================

private theorem D_rec_iter_closed (alpha c : Rat) :
    ∀ l : Nat, D_rec_iter alpha c l =
      (1 - (1 / 2 : Rat) ^ l) * (1 / (alpha * c)) + (1 / 2 : Rat) ^ l * (alpha * c)
  | 0 => by
    simp [D_rec_iter]
    grind
  | l + 1 => by
    simp only [D_rec_iter]
    rw [D_rec_iter_closed alpha c l, Rat.pow_succ]
    grind

private theorem c_mul_inv_alpha_c {alpha c : Rat} (halpha : alpha ≠ 0) (hc : c ≠ 0) :
    c * (1 / (alpha * c)) = 1 / alpha := by
  have hac : alpha * c ≠ 0 := by
    intro h
    have : alpha * (c * c⁻¹) = 0 := by
      rw [← Rat.mul_assoc, h, Rat.zero_mul]
    rw [Rat.mul_inv_cancel c hc, Rat.mul_one] at this
    exact halpha this
  have h1 : (alpha * c) * (c * (1 / (alpha * c))) = (alpha * c) * (1 / alpha) := by
    have lhs : (alpha * c) * (c * (1 / (alpha * c))) = c := by
      rw [Rat.mul_comm c (1 / (alpha * c)), ← Rat.mul_assoc,
        rat_mul_div_cancel_left hac, Rat.one_mul]
    have rhs : (alpha * c) * (1 / alpha) = c := by
      rw [Rat.mul_comm alpha c, Rat.mul_assoc, rat_mul_div_cancel_left halpha, Rat.mul_one]
    rw [lhs, rhs]
  have h2 := congrArg (fun t => (alpha * c)⁻¹ * t) h1
  have hinv : (alpha * c)⁻¹ * (alpha * c) = 1 := by
    rw [Rat.mul_comm, Rat.mul_inv_cancel (alpha * c) hac]
  have hl : (alpha * c)⁻¹ * (alpha * c * (c * (1 / (alpha * c)))) = c * (1 / (alpha * c)) := by
    rw [← Rat.mul_assoc, hinv, Rat.one_mul]
  have hr : (alpha * c)⁻¹ * (alpha * c * (1 / alpha)) = 1 / alpha := by
    rw [← Rat.mul_assoc, hinv, Rat.one_mul]
  rw [hl, hr] at h2
  exact h2

private theorem c_mul_D_rec {alpha c : Rat} (halpha : alpha ≠ 0) (hc : c ≠ 0) (k : Nat) :
    c * D_rec alpha c k =
      (1 - (1 / 2 : Rat) ^ (k - 1)) / alpha + (1 / 2 : Rat) ^ (k - 1) * alpha * (c * c) := by
  unfold D_rec
  rw [D_rec_iter_closed]
  have h1 : c * ((1 - (1 / 2 : Rat) ^ (k - 1)) * (1 / (alpha * c))) =
      (1 - (1 / 2 : Rat) ^ (k - 1)) / alpha := by
    have hc_inv := c_mul_inv_alpha_c halpha hc
    calc
      c * ((1 - (1 / 2 : Rat) ^ (k - 1)) * (1 / (alpha * c)))
          = (1 - (1 / 2 : Rat) ^ (k - 1)) * (c * (1 / (alpha * c))) := by grind
      _ = (1 - (1 / 2 : Rat) ^ (k - 1)) * (1 / alpha) := by rw [hc_inv]
      _ = (1 - (1 / 2 : Rat) ^ (k - 1)) / alpha := by grind
  rw [Rat.mul_add, h1]
  grind

theorem D_rec_leading_le_one_iff {alpha : Rat} (halpha : (0 : Rat) < alpha) (k : Nat) :
    (1 - (1 / 2 : Rat) ^ (k - 1)) / alpha ≤ 1 ↔ 1 - (1 / 2 : Rat) ^ (k - 1) ≤ alpha := by
  rw [rat_div_le_iff_le_mul halpha, Rat.one_mul]

theorem D_rec_small_c_stable_iff {alpha : Rat} (halpha : (0 : Rat) < alpha) {k : Nat} (hk : 2 ≤ k) :
    (∃ c : Rat, (0 : Rat) < c ∧ c ≤ D_rec alpha c k ∧ c * D_rec alpha c k ≤ 1) ↔
      1 - (1 / 2 : Rat) ^ (k - 1) < alpha := by
  have halpha0 : alpha ≠ 0 := Rat.ne_of_gt halpha
  let p : Rat := (1 / 2 : Rat) ^ (k - 1)
  let w : Rat := 1 - p
  have hp_pos : (0 : Rat) < p := Rat.pow_pos (by grind)
  have hp_le_one : p ≤ 1 := half_pow_le_one (k - 1)
  have hp_le_half : p ≤ 1 / 2 := half_pow_le_half_of_pos (by omega)
  have hw_pos : (0 : Rat) < w := by grind
  constructor
  · rintro ⟨c, hc0, _, hcd⟩
    have hc_ne : c ≠ 0 := Rat.ne_of_gt hc0
    have hformula : c * D_rec alpha c k = w / alpha + p * alpha * (c * c) :=
      c_mul_D_rec halpha0 hc_ne k
    have hcc : (0 : Rat) < c * c := Rat.mul_pos hc0 hc0
    have hpa : (0 : Rat) < p * alpha := Rat.mul_pos hp_pos halpha
    have hrem : (0 : Rat) < p * alpha * (c * c) := Rat.mul_pos hpa hcc
    have hlt : w / alpha < 1 := by
      rw [hformula] at hcd
      grind
    have hlt' := (rat_div_lt_iff_lt_mul halpha).mp hlt
    simpa [Rat.one_mul, w, p] using hlt'
  · intro hwa
    have hwa' : w < alpha := hwa
    let L : Rat := w / alpha
    have hL_pos : (0 : Rat) < L := rat_div_pos hw_pos halpha
    have hL_lt_one : L < 1 := (rat_div_lt_iff_lt_mul halpha).mpr (by simpa [Rat.one_mul] using hwa')
    have h1L_pos : (0 : Rat) < 1 - L := by grind
    let q : Rat := (1 - L) / alpha
    have hq_pos : (0 : Rat) < q := rat_div_pos h1L_pos halpha
    let m1 : Rat := if L ≤ q then L else q
    let c : Rat := if (1 : Rat) ≤ m1 then 1 else m1
    have hm1_pos : (0 : Rat) < m1 := by
      dsimp only [m1]
      split
      · exact hL_pos
      · exact hq_pos
    have hm1_le_L : m1 ≤ L := by
      dsimp only [m1]
      split <;> grind
    have hm1_le_q : m1 ≤ q := by
      dsimp only [m1]
      split <;> grind
    have hc_pos : (0 : Rat) < c := by
      dsimp only [c]
      split
      · decide
      · exact hm1_pos
    have hc_le_one : c ≤ 1 := by
      dsimp only [c]
      split <;> grind
    have hc_le_m1 : c ≤ m1 := by
      dsimp only [c]
      split <;> grind
    have hc_le_L : c ≤ L := Rat.le_trans hc_le_m1 hm1_le_L
    have hc_le_q : c ≤ q := Rat.le_trans hc_le_m1 hm1_le_q
    have hc_ne : c ≠ 0 := Rat.ne_of_gt hc_pos
    have hcc_le_c : c * c ≤ c := by
      have h := Rat.mul_le_mul_of_nonneg_right hc_le_one (Rat.le_of_lt hc_pos)
      simpa [Rat.one_mul] using h
    have hcc_pos : (0 : Rat) ≤ c * c := Rat.le_of_lt (Rat.mul_pos hc_pos hc_pos)
    have hformula : c * D_rec alpha c k = L + p * alpha * (c * c) :=
      c_mul_D_rec halpha0 hc_ne k
    have hrem_nonneg : (0 : Rat) ≤ p * alpha * (c * c) :=
      Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt hp_pos) (Rat.le_of_lt halpha)) hcc_pos
    have hc_le_D : c ≤ D_rec alpha c k := by
      apply rat_le_of_mul_le_mul_left hc_pos
      rw [hformula]
      have hcc_le_L : c * c ≤ L := Rat.le_trans hcc_le_c hc_le_L
      grind
    have hcd_le_one : c * D_rec alpha c k ≤ 1 := by
      rw [hformula]
      have hcc_le_q : c * c ≤ q := Rat.le_trans hcc_le_c hc_le_q
      have ha_cc : alpha * (c * c) ≤ 1 - L := by
        have h := Rat.mul_le_mul_of_nonneg_left hcc_le_q (Rat.le_of_lt halpha)
        dsimp only [q] at h
        rwa [rat_mul_div_cancel_left halpha0] at h
      have hpa_cc : p * (alpha * (c * c)) ≤ 1 * (alpha * (c * c)) :=
        Rat.mul_le_mul_of_nonneg_right hp_le_one (Rat.mul_nonneg (Rat.le_of_lt halpha) hcc_pos)
      rw [Rat.one_mul] at hpa_cc
      have : p * alpha * (c * c) ≤ 1 - L := by
        rw [Rat.mul_assoc]
        exact Rat.le_trans hpa_cc ha_cc
      grind
    exact ⟨c, hc_pos, hc_le_D, hcd_le_one⟩

-- ============================================================================
-- PART 2: CANONICAL 2-CELL MUSTA-FORCE G(pi) ERROR BOUNDS & LIMIT
-- ============================================================================

private theorem musta_state_closed (nu : Rat) :
    ∀ m : Nat,
      (musta_state nu m).2 = (musta_r nu) ^ m ∧
      (1 - musta_r nu) * (musta_state nu m).1 = -nu * (1 - (musta_r nu) ^ m)
  | 0 => by
    simp [musta_state]
    grind
  | m + 1 => by
    have ⟨hD, hS⟩ := musta_state_closed nu m
    simp only [musta_state]
    constructor
    · rw [hD, Rat.pow_succ]
      grind
    · rw [hD, Rat.pow_succ]
      have hmul : (1 - musta_r nu) * ((musta_state nu m).1 - nu * (musta_r nu) ^ m) =
          (1 - musta_r nu) * (musta_state nu m).1 - nu * (1 - musta_r nu) * (musta_r nu) ^ m := by
        grind
      rw [hmul, hS]
      grind

private theorem one_add_sq_mul_Gpi_err {c : Rat} (hc : c ≠ 0) (k : Nat) :
    (1 + c * c) * (musta_Gpi c k - (1 - (1 / 2 : Rat) ^ (k - 1))) =
      (1 + c * c) * (1 / 2 : Rat) ^ (k - 1) -
      4 * (c * c) * (1 - (musta_r c) ^ (k - 1)) -
      (1 + c * c) * (1 + c * c) * (musta_r c) ^ (k - 1) := by
  have ⟨hD, hS⟩ := musta_state_closed c (k - 1)
  have h1r : 1 - musta_r c = (1 + c * c) / 2 := by
    unfold musta_r
    grind
  have hS' : (1 + c * c) * (musta_state c (k - 1)).1 =
      -(2 * c) * (1 - (musta_r c) ^ (k - 1)) := by
    rw [h1r] at hS
    grind
  have hc_inv : c * (1 / c) = 1 := rat_mul_div_cancel_left hc
  have h2cD0 : 2 * c * musta_D0 c = c * c + 1 := by
    unfold musta_D0
    have : 2 * c * ((c + 1 / c) / 2) = c * c + c * (1 / c) := by grind
    rw [this, hc_inv]
  have hGpi : musta_Gpi c k - (1 - (1 / 2 : Rat) ^ (k - 1)) =
      (1 / 2 : Rat) ^ (k - 1) - 2 * c * musta_Deff c k := by
    unfold musta_Gpi
    grind
  have hDeff : 2 * c * musta_Deff c k =
      -(2 * c) * (musta_state c (k - 1)).1 + (c * c + 1) * (musta_r c) ^ (k - 1) := by
    unfold musta_Deff
    dsimp only
    rw [hD]
    have : 2 * c * (-(musta_state c (k - 1)).1 + musta_D0 c * (musta_r c) ^ (k - 1)) =
        -(2 * c) * (musta_state c (k - 1)).1 + (2 * c * musta_D0 c) * (musta_r c) ^ (k - 1) := by
      grind
    rw [this, h2cD0]
  rw [hGpi, hDeff]
  have hprod : (1 + c * c) * (-(2 * c) * (musta_state c (k - 1)).1) =
      4 * (c * c) * (1 - (musta_r c) ^ (k - 1)) := by
    have : (1 + c * c) * (-(2 * c) * (musta_state c (k - 1)).1) =
        -(2 * c) * ((1 + c * c) * (musta_state c (k - 1)).1) := by grind
    rw [this, hS']
    grind
  grind

theorem musta_Gpi_error_bounds {c : Rat} (hc0 : (0 : Rat) < c) (hc1 : c ≤ 1)
    {k : Nat} (_hk : 1 ≤ k) :
    -(5 * (c * c)) ≤ musta_Gpi c k - (1 - (1 / 2 : Rat) ^ (k - 1)) ∧
    musta_Gpi c k - (1 - (1 / 2 : Rat) ^ (k - 1)) ≤ -((1 / 2 : Rat) * (c * c)) := by
  have hc_ne : c ≠ 0 := Rat.ne_of_gt hc0
  let x : Rat := c * c
  let m : Nat := k - 1
  let r : Rat := musta_r c
  let E : Rat := musta_Gpi c k - (1 - (1 / 2 : Rat) ^ m)
  have hx_pos : (0 : Rat) < x := Rat.mul_pos hc0 hc0
  have hx_nonneg : (0 : Rat) ≤ x := Rat.le_of_lt hx_pos
  have hx_le_one : x ≤ 1 := by
    have h1 : c * c ≤ 1 * c := Rat.mul_le_mul_of_nonneg_right hc1 (Rat.le_of_lt hc0)
    rw [Rat.one_mul] at h1
    exact Rat.le_trans h1 hc1
  have h1x_pos : (0 : Rat) < 1 + x := by grind
  have hr_eq : r = (1 - x) / 2 := by rfl
  have hr_nonneg : (0 : Rat) ≤ r := by
    rw [hr_eq]; grind
  have hr_le_half : r ≤ 1 / 2 := by
    rw [hr_eq]; grind
  have hrm_nonneg : (0 : Rat) ≤ r ^ m := Rat.pow_nonneg hr_nonneg
  have hrm_le_halfm : r ^ m ≤ (1 / 2 : Rat) ^ m :=
    rat_pow_le_pow_left hr_nonneg hr_le_half m
  have hE_eq : (1 + x) * E =
      (1 + x) * (1 / 2 : Rat) ^ m - 4 * x * (1 - r ^ m) - (1 + x) * (1 + x) * r ^ m :=
    one_add_sq_mul_Gpi_err hc_ne k
  constructor
  · -- Lower bound: -(5 * x) ≤ E
    change -(5 * x) ≤ E
    apply rat_le_of_mul_le_mul_left h1x_pos
    rw [hE_eq]
    have ht1 : (0 : Rat) ≤ (1 + x) * ((1 / 2 : Rat) ^ m - r ^ m) :=
      Rat.mul_nonneg (Rat.le_of_lt h1x_pos) (by grind)
    have ht2 : (0 : Rat) ≤ x * (3 - x) * r ^ m :=
      Rat.mul_nonneg (Rat.mul_nonneg hx_nonneg (by grind)) hrm_nonneg
    have ht3 : (0 : Rat) ≤ x * x := Rat.mul_nonneg hx_nonneg hx_nonneg
    have hdiff : (1 + x) * (1 / 2 : Rat) ^ m - 4 * x * (1 - r ^ m) - (1 + x) * (1 + x) * r ^ m -
        (1 + x) * -(5 * x) =
        (1 + x) * ((1 / 2 : Rat) ^ m - r ^ m) + x * (3 - x) * r ^ m + x + 5 * (x * x) := by
      grind
    grind
  · -- Upper bound: E ≤ -((1 / 2) * x)
    change E ≤ -((1 / 2 : Rat) * x)
    apply rat_le_of_mul_le_mul_left h1x_pos
    rw [hE_eq]
    have hr_factor : r = (1 / 2 : Rat) * (1 - x) := by
      rw [hr_eq]; grind
    have hrm_factor : r ^ m = (1 / 2 : Rat) ^ m * (1 - x) ^ m := by
      rw [hr_factor, rat_mul_pow]
    have h1xm2 : (1 - x) * (1 - x) * (1 - x) ^ m = (1 - x) ^ (m + 2) := by
      rw [Rat.pow_succ, Rat.pow_succ]
      grind
    have hbern : 1 - ((m + 2 : Nat) : Rat) * x ≤ (1 - x) ^ (m + 2) :=
      rat_bernoulli hx_nonneg hx_le_one (m + 2)
    have hcast2 : ((m + 2 : Nat) : Rat) = (m : Rat) + 2 := by
      rw [← Rat.intCast_natCast, ← Rat.intCast_natCast]
      have : ((m + 2 : Nat) : Int) = (m : Int) + 2 := by omega
      rw [this, Rat.intCast_add]
      rfl
    rw [hcast2] at hbern
    have hstep1 : (1 + x) - (1 - x) ^ (m + 2) ≤ ((m : Rat) + 3) * x := by grind
    have hhalfm_nonneg : (0 : Rat) ≤ (1 / 2 : Rat) ^ m := Rat.pow_nonneg (by grind)
    have hstep2 : (1 / 2 : Rat) ^ m * ((1 + x) - (1 - x) ^ (m + 2)) ≤
        (1 / 2 : Rat) ^ m * (((m : Rat) + 3) * x) :=
      Rat.mul_le_mul_of_nonneg_left hstep1 hhalfm_nonneg
    have hcoef : ((m : Rat) + 3) * (1 / 2 : Rat) ^ m ≤ 3 :=
      nat_plus_three_mul_half_pow_le_three m
    have hstep3 : ((m : Rat) + 3) * (1 / 2 : Rat) ^ m * x ≤ 3 * x :=
      Rat.mul_le_mul_of_nonneg_right hcoef hx_nonneg
    have hstep4 : (1 / 2 : Rat) ^ m * ((1 + x) - (1 - x) ^ (m + 2)) ≤ 3 * x := by
      have heq : (1 / 2 : Rat) ^ m * (((m : Rat) + 3) * x) =
          ((m : Rat) + 3) * (1 / 2 : Rat) ^ m * x := by grind
      rw [heq] at hstep2
      exact Rat.le_trans hstep2 hstep3
    have hstep5 : 3 * x ≤ x * (7 - x) / 2 := by
      have : (0 : Rat) ≤ x * (1 - x) := Rat.mul_nonneg hx_nonneg (by grind)
      grind
    have hfinal : (1 / 2 : Rat) ^ m * ((1 + x) - (1 - x) ^ (m + 2)) ≤ x * (7 - x) / 2 :=
      Rat.le_trans hstep4 hstep5
    have hrew : (1 + x) * -((1 / 2 : Rat) * x) -
        ((1 + x) * (1 / 2 : Rat) ^ m - 4 * x * (1 - r ^ m) - (1 + x) * (1 + x) * r ^ m) =
        x * (7 - x) / 2 - (1 / 2 : Rat) ^ m * ((1 + x) - (1 - x) ^ (m + 2)) := by
      rw [hrm_factor, ← h1xm2]
      grind
    grind

theorem musta_Gpi_small_c_limit {k : Nat} (hk : 1 ≤ k) {eps : Rat} (heps : (0 : Rat) < eps) :
    ∃ delta : Rat, (0 : Rat) < delta ∧
      ∀ c : Rat, (0 : Rat) < c → c < delta →
        Rat.abs (musta_Gpi c k - (1 - (1 / 2 : Rat) ^ (k - 1))) < eps := by
  let q : Rat := eps / 5
  have hq_pos : (0 : Rat) < q := rat_div_pos heps (by decide)
  let delta : Rat := if (1 : Rat) ≤ q then 1 else q
  have hdelta_pos : (0 : Rat) < delta := by
    dsimp only [delta]
    split
    · decide
    · exact hq_pos
  have hdelta_le_one : delta ≤ 1 := by
    dsimp only [delta]
    split <;> grind
  have hdelta_le_q : delta ≤ q := by
    dsimp only [delta]
    split <;> grind
  refine ⟨delta, hdelta_pos, ?_⟩
  intro c hc0 hcdelta
  have hc1 : c ≤ 1 := by grind
  have ⟨hlo, hhi⟩ := musta_Gpi_error_bounds hc0 hc1 hk
  have hcc_pos : (0 : Rat) < c * c := Rat.mul_pos hc0 hc0
  have hE_nonpos : musta_Gpi c k - (1 - (1 / 2 : Rat) ^ (k - 1)) ≤ 0 := by
    have : -((1 / 2 : Rat) * (c * c)) ≤ 0 := by grind
    exact Rat.le_trans hhi this
  rw [Rat.abs_of_nonpos hE_nonpos]
  have hcc_le_c : c * c ≤ c := by
    have h := Rat.mul_le_mul_of_nonneg_right hc1 (Rat.le_of_lt hc0)
    simpa [Rat.one_mul] using h
  have hc_lt_q : c < q := by grind
  have hcc_lt_q : c * c < q := by grind
  have h5cc_lt : 5 * (c * c) < eps := by
    have h := Rat.mul_lt_mul_of_pos_left hcc_lt_q (c := (5 : Rat)) (by decide)
    dsimp only [q] at h
    rwa [rat_mul_div_cancel_left (by decide)] at h
  grind

-- ============================================================================
-- VERIFICATION OF SHARED NEGATIVE CONTROL OBJECTS (must fail to certify)
-- ============================================================================

theorem ctrl_neg_false_c1_alpha_half_refuted : ¬ ((1 : Rat) ≤ musta_Deff (1 / 2) 2) := by
  have h : musta_Deff (1 / 2) 2 = 31 / 32 := by
    simp [musta_Deff, musta_state, musta_D0, musta_r]
    grind
  rw [h]
  grind

theorem ctrl_neg_false_k1_alpha_quarter_refuted :
    ¬ ((1 / 100 : Rat) * musta_Deff (1 / 400) 1 ≤ 1) := by
  have h : (1 / 100 : Rat) * musta_Deff (1 / 400) 1 = 160001 / 80000 := by
    simp [musta_Deff, musta_state, musta_D0]
    grind
  rw [h]
  grind

-- ============================================================================
-- AXIOM AUDIT
-- ============================================================================

#print axioms D_rec_leading_le_one_iff
#print axioms D_rec_small_c_stable_iff
#print axioms musta_Gpi_error_bounds
#print axioms musta_Gpi_small_c_limit
#print axioms ctrl_neg_false_c1_alpha_half_refuted
#print axioms ctrl_neg_false_k1_alpha_quarter_refuted
