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

-- Helper lemmas for closed form and stability
private theorem musta_state_closed_form (nu : Rat) :
    ∀ n : Nat,
      (1 - musta_r nu) * (-(musta_state nu n).1) = nu * (1 - (musta_r nu) ^ n) ∧
      (musta_state nu n).2 = (musta_r nu) ^ n
  | 0 => by
      simp [musta_state]
      grind
  | n + 1 => by
      have ih := musta_state_closed_form nu n
      rcases ih with ⟨ihS, ihD⟩
      simp only [musta_state]
      constructor
      · rw [ihD]
        grind
      · rw [ihD]
        grind

private theorem rat_mul_div_self (nu : Rat) (hnu : nu ≠ 0) : nu * (1 / nu) = 1 := by
  grind

theorem musta_Deff_closed_form (nu : Rat) (hnu : nu ≠ 0) (k : Nat) (hk : 1 ≤ k) :
    nu * (1 + nu * nu) * musta_Deff nu k = 2 * nu * nu + 2 * (musta_r nu) ^ (k + 1) := by
  cases k with
  | zero => contradiction
  | succ n =>
    have hst := musta_state_closed_form nu n
    rcases hst with ⟨hS, hD⟩
    have hinv : nu * (1 / nu) = 1 := rat_mul_div_self nu hnu
    have hDeff : musta_Deff nu (n + 1) = -(musta_state nu n).1 + musta_D0 nu * (musta_state nu n).2 := by
      simp [musta_Deff]
    rw [hDeff, hD]
    unfold musta_D0
    have hr : 2 * musta_r nu = 1 - nu * nu := by
      unfold musta_r
      grind
    have hpow : (musta_r nu) ^ (n + 1 + 1) = (musta_r nu) ^ n * musta_r nu * musta_r nu := by
      grind
    grind

-- Concrete refutations
theorem refutation_k2_alpha_half_c1 : musta_Deff (1 / 2) 2 < 1 := by
  have h := musta_Deff_closed_form (1 / 2) (by grind) 2 (by decide)
  have hr : musta_r (1 / 2) = 3 / 8 := by unfold musta_r; grind
  rw [hr] at h
  grind

theorem refutation_k3_alpha_three_quarters_c1 : musta_Deff (3 / 4) 3 < 1 := by
  have h := musta_Deff_closed_form (3 / 4) (by grind) 3 (by decide)
  have hr : musta_r (3 / 4) = 7 / 32 := by unfold musta_r; grind
  rw [hr] at h
  grind

theorem refutation_k3_small_c_alpha_quarter_stable :
    (1 / 100 : Rat) ≤ musta_Deff (1 / 400) 3 ∧ (1 / 100 : Rat) * musta_Deff (1 / 400) 3 ≤ 1 := by
  have h := musta_Deff_closed_form (1 / 400) (by grind) 3 (by decide)
  have hr : musta_r (1 / 400) = (1 - (1 / 400 : Rat) * (1 / 400)) / 2 := rfl
  rw [hr] at h
  grind

private theorem rat_pow_nonneg {x : Rat} (hx : 0 ≤ x) : ∀ n : Nat, 0 ≤ x ^ n
  | 0 => by grind
  | n + 1 => by
      have ih := rat_pow_nonneg hx n
      have hmul : 0 ≤ x ^ n * x := Rat.mul_nonneg ih hx
      have hsucc : x ^ (n + 1) = x ^ n * x := by grind
      rw [hsucc]
      exact hmul

private theorem rat_pow_le_one {x : Rat} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : ∀ n : Nat, x ^ n ≤ 1
  | 0 => by grind
  | n + 1 => by
      have ih := rat_pow_le_one hx0 hx1 n
      have h0 : 0 ≤ x ^ n := rat_pow_nonneg hx0 n
      have h1 : x ^ n * x ≤ x ^ n := by
        have := Rat.mul_nonneg h0 (show 0 ≤ 1 - x by grind)
        grind
      have hsucc : x ^ (n + 1) = x ^ n * x := by grind
      rw [hsucc]
      exact Rat.le_trans h1 ih

theorem musta_alpha1_stable (k : Nat) (hk : 1 ≤ k) (c : Rat) (hc0 : 0 < c) (hc1 : c ≤ 1) :
    c ≤ musta_Deff c k ∧ c * musta_Deff c k ≤ 1 := by
  have hc_ne : c ≠ 0 := by grind
  have hcf := musta_Deff_closed_form c hc_ne k hk
  have hc2_nonneg : 0 ≤ c * c := Rat.mul_nonneg (by grind) (by grind)
  have h1c2_pos : 0 < 1 + c * c := by grind
  have hc_1c2_pos : 0 < c * (1 + c * c) := Rat.mul_pos hc0 h1c2_pos
  have hc2_le1 : c * c ≤ 1 := by
    have h1 : 0 ≤ c * (1 - c) := Rat.mul_nonneg (by grind) (by grind)
    grind
  have hr_nonneg : 0 ≤ musta_r c := by
    unfold musta_r
    grind
  have hr_le1 : musta_r c ≤ 1 := by
    unfold musta_r
    grind
  have hr_pow_nonneg : 0 ≤ (musta_r c) ^ (k + 1) := rat_pow_nonneg hr_nonneg (k + 1)
  have hr_pow_k_le1 : (musta_r c) ^ k ≤ 1 := rat_pow_le_one hr_nonneg hr_le1 k
  have hr_pow_le_r : (musta_r c) ^ (k + 1) ≤ musta_r c := by
    have hdiff : 0 ≤ (1 - (musta_r c) ^ k) * musta_r c :=
      Rat.mul_nonneg (by grind) hr_nonneg
    have hsucc : (musta_r c) ^ (k + 1) = (musta_r c) ^ k * musta_r c := by grind
    rw [hsucc]
    grind
  constructor
  · -- c ≤ musta_Deff c k
    refine Decidable.byContradiction fun hlt => ?_
    have hlt' : musta_Deff c k < c := by grind
    have hmul : c * (1 + c * c) * musta_Deff c k < c * (1 + c * c) * c := by
      have hpos : 0 < c * (1 + c * c) * (c - musta_Deff c k) :=
        Rat.mul_pos hc_1c2_pos (by grind)
      grind
    rw [hcf] at hmul
    have hge : 0 ≤ c * c * (1 - c * c) := Rat.mul_nonneg hc2_nonneg (by grind)
    grind
  · -- c * musta_Deff c k ≤ 1
    refine Decidable.byContradiction fun hgt => ?_
    have hgt' : 1 < c * musta_Deff c k := by grind
    have hmul : (1 + c * c) * 1 < (1 + c * c) * (c * musta_Deff c k) := by
      have hpos : 0 < (1 + c * c) * (c * musta_Deff c k - 1) :=
        Rat.mul_pos h1c2_pos (by grind)
      grind
    have hrew : (1 + c * c) * (c * musta_Deff c k) = c * (1 + c * c) * musta_Deff c k := by
      grind
    rw [hrew, hcf] at hmul
    have hr_def : 2 * musta_r c = 1 - c * c := by
      unfold musta_r
      grind
    grind

-- Verify negation of shared negative control objects
private theorem ctrl_neg_false_c1_alpha_half_refuted : ¬ ((1 : Rat) ≤ musta_Deff (1 / 2) 2) := by
  have h := refutation_k2_alpha_half_c1
  grind

private theorem ctrl_neg_false_k1_alpha_quarter_refuted :
    ¬ ((1 / 100 : Rat) * musta_Deff (1 / 400) 1 ≤ 1) := by
  have h := musta_Deff_closed_form (1 / 400) (by grind) 1 (by decide)
  have hr : musta_r (1 / 400) = (1 - (1 / 400 : Rat) * (1 / 400)) / 2 := rfl
  rw [hr] at h
  grind

#print axioms refutation_k2_alpha_half_c1
#print axioms refutation_k3_alpha_three_quarters_c1
#print axioms refutation_k3_small_c_alpha_quarter_stable
#print axioms musta_Deff_closed_form
#print axioms musta_alpha1_stable
