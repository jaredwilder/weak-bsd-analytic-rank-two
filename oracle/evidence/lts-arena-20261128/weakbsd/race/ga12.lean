import Mathlib
/-! GAP A piece 10: ζ = e^{2πi/20} satisfies Φ₂₀(ζ) = ζ⁸ − ζ⁶ + ζ⁴ − ζ² + 1 = 0, and ζ⁵ = i. -/

open Complex

noncomputable def ζ20 : ℂ := cexp (2 * Real.pi * I / 20)

theorem ζ20_pow (k : ℕ) : ζ20 ^ k = cexp (2 * Real.pi * I * k / 20) := by
  unfold ζ20; rw [← Complex.exp_nat_mul]; congr 1; ring

theorem ζ20_pow_ten : ζ20 ^ 10 = -1 := by
  rw [ζ20_pow]; push_cast
  rw [show 2 * (Real.pi : ℂ) * I * 10 / 20 = Real.pi * I by ring, Complex.exp_pi_mul_I]

theorem ζ20_five : ζ20 ^ 5 = I := by
  rw [ζ20_pow]; push_cast
  rw [show 2 * (Real.pi : ℂ) * I * 5 / 20 = (Real.pi / 2 : ℂ) * I by ring]
  rw [show ((Real.pi / 2 : ℂ)) = ((Real.pi / 2 : ℝ) : ℂ) by push_cast; ring, Complex.exp_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

theorem ζ20_sq_add_one_ne : ζ20 ^ 2 + 1 ≠ 0 := by
  rw [ζ20_pow]; push_cast
  rw [show 2 * (Real.pi : ℂ) * I * 2 / 20 = ((Real.pi / 5 : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  intro h
  have him := congrArg Complex.im h
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_im, mul_zero, mul_one, zero_add, add_zero, sub_zero, Complex.zero_im] at him
  have : 0 < Real.sin (Real.pi / 5) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  linarith

theorem ζ20_phi : ζ20 ^ 8 - ζ20 ^ 6 + ζ20 ^ 4 - ζ20 ^ 2 + 1 = 0 := by
  have h : (ζ20 ^ 2 + 1) * (ζ20 ^ 8 - ζ20 ^ 6 + ζ20 ^ 4 - ζ20 ^ 2 + 1) = 0 := by
    have : (ζ20 ^ 2 + 1) * (ζ20 ^ 8 - ζ20 ^ 6 + ζ20 ^ 4 - ζ20 ^ 2 + 1) = ζ20 ^ 10 + 1 := by ring
    rw [this, ζ20_pow_ten]; ring
  rcases mul_eq_zero.1 h with h1 | h1
  · exact absurd h1 ζ20_sq_add_one_ne
  · exact h1



/-! GAP A piece 12: every additive character value e(k/20) is the power ζ20^(k mod 20). -/
theorem expζ (k : ℤ) : cexp (2 * Real.pi * I * k / 20) = ζ20 ^ ((k % 20).toNat) := by
  have hk : k = 20 * (k / 20) + k % 20 := by omega
  have h0 : 0 ≤ k % 20 := Int.emod_nonneg k (by norm_num)
  rw [ζ20_pow]
  have : ((((k % 20).toNat : ℕ) : ℤ) : ℂ) = ((k % 20 : ℤ) : ℂ) := by
    rw [Int.toNat_of_nonneg h0]
  have e : 2 * (Real.pi : ℂ) * I * (k : ℂ) / 20 =
      ((k / 20 : ℤ) : ℂ) * (2 * Real.pi * I) + 2 * Real.pi * I * ((k % 20 : ℤ) : ℂ) / 20 := by
    conv_lhs => rw [hk]
    push_cast; ring
  rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
  congr 1
  rw [← this]; push_cast; ring

#print axioms expζ
