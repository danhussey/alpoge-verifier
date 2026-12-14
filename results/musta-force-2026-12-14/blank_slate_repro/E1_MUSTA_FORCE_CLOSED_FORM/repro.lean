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

private theorem rat_pow_succ (x : Rat) (n : Nat) : x ^ (n + 1) = x ^ n * x :=
  Rat.pow_succ x n

private theorem one_sub_musta_r (nu : Rat) :
    1 - musta_r nu = (1 + nu * nu) / 2 := by
  unfold musta_r
  grind

private theorem nu_mul_musta_D0 (nu : Rat) (hnu : nu ≠ 0) :
    nu * musta_D0 nu = 1 - musta_r nu := by
  have hinv : nu * (1 / nu) = 1 := by
    rw [Rat.div_def, Rat.one_mul, Rat.mul_inv_cancel nu hnu]
  unfold musta_D0 musta_r
  grind

private theorem sq_one_sub_r_sub_nu_sq (nu : Rat) :
    (1 - musta_r nu) * (1 - musta_r nu) - nu * nu = musta_r nu * musta_r nu := by
  unfold musta_r
  grind

private theorem rat_sq_nonneg (x : Rat) : (0 : Rat) ≤ x * x := by
  by_cases h : (0 : Rat) ≤ x
  · exact Rat.mul_nonneg h h
  · have hle : x ≤ 0 := by grind
    have hneg : (0 : Rat) ≤ -x := by grind
    have hprod : (0 : Rat) ≤ (-x) * (-x) := Rat.mul_nonneg hneg hneg
    have heq : (-x) * (-x) = x * x := by grind
    rw [heq] at hprod
    exact hprod

private theorem one_sub_musta_r_ne_zero (nu : Rat) :
    1 - musta_r nu ≠ 0 := by
  have hsq : (0 : Rat) ≤ nu * nu := rat_sq_nonneg nu
  have hdef : 1 - musta_r nu = (1 + nu * nu) / 2 := one_sub_musta_r nu
  intro h0
  rw [hdef] at h0
  have h1 : 1 + nu * nu = 0 := by grind
  grind

theorem musta_state_closed_form (nu : Rat) (n : Nat) :
    (1 - musta_r nu) * (-(musta_state nu n).1) = nu * (1 - (musta_r nu) ^ n) ∧
    (musta_state nu n).2 = (musta_r nu) ^ n := by
  induction n with
  | zero =>
      simp [musta_state, Rat.pow_zero]
      grind
  | succ n ih =>
      rcases ih with ⟨ih1, ih2⟩
      have hstep :
          musta_state nu (n + 1) =
            ((musta_state nu n).1 - nu * (musta_state nu n).2,
             musta_r nu * (musta_state nu n).2) := by
        simp [musta_state]
      rw [hstep]
      constructor
      · have hpow : (musta_r nu) ^ (n + 1) = (musta_r nu) ^ n * musta_r nu :=
          rat_pow_succ (musta_r nu) n
        grind
      · have hpow : (musta_r nu) ^ (n + 1) = (musta_r nu) ^ n * musta_r nu :=
          rat_pow_succ (musta_r nu) n
        grind

theorem musta_Deff_closed_form_mul (nu : Rat) (n : Nat) (hnu : nu ≠ 0) :
    nu * (1 - musta_r nu) * musta_Deff nu (n + 1) = nu * nu + (musta_r nu) ^ (n + 2) := by
  have hdef :
      musta_Deff nu (n + 1) =
        -(musta_state nu n).1 + musta_D0 nu * (musta_state nu n).2 := by
    simp [musta_Deff]
  rw [hdef]
  rcases musta_state_closed_form nu n with ⟨hS, hD⟩
  have hD0 : nu * musta_D0 nu = 1 - musta_r nu := nu_mul_musta_D0 nu hnu
  have hsq : (1 - musta_r nu) * (1 - musta_r nu) - nu * nu = musta_r nu * musta_r nu :=
    sq_one_sub_r_sub_nu_sq nu
  have hpow1 : (musta_r nu) ^ (n + 1) = (musta_r nu) ^ n * musta_r nu :=
    rat_pow_succ (musta_r nu) n
  have hpow2 : (musta_r nu) ^ (n + 2) = (musta_r nu) ^ (n + 1) * musta_r nu :=
    rat_pow_succ (musta_r nu) (n + 1)
  grind

theorem musta_Deff_closed_form (nu : Rat) (n : Nat) (hnu : nu ≠ 0) :
    musta_Deff nu (n + 1) =
      (nu * nu + (musta_r nu) ^ (n + 2)) / (nu * (1 - musta_r nu)) := by
  have hmul := musta_Deff_closed_form_mul nu n hnu
  have hr : 1 - musta_r nu ≠ 0 := one_sub_musta_r_ne_zero nu
  have hden : nu * (1 - musta_r nu) ≠ 0 := by
    intro h0
    have hmul0 := Rat.mul_eq_zero.mp h0
    cases hmul0 with
    | inl h => exact hnu h
    | inr h => exact hr h
  rw [← hmul, Rat.div_def]
  have hcancel : (nu * (1 - musta_r nu)) * (nu * (1 - musta_r nu))⁻¹ = 1 :=
    Rat.mul_inv_cancel _ hden
  grind

#print axioms musta_state_closed_form
#print axioms musta_Deff_closed_form_mul
#print axioms musta_Deff_closed_form
