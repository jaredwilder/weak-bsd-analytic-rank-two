
/- /kbk process r8: G-SIDE lattice expansion, Mathlib's own term shapes (cexp/rexp, explicit casts). -/
open Complex Real in
theorem cos_sin_product_hasSum (a b : ℝ) {t : ℝ} (ht : 0 < t) :
    HasSum (fun jk : ℤ × ℤ => (cexp (2 * π * I * a * jk.1) * rexp (-π * jk.1 ^ 2 * t)) *
        (-I * jk.2 * cexp (2 * π * I * b * jk.2) * rexp (-π * jk.2 ^ 2 * t)))
      ((cosKernel a t : ℂ) * (sinKernel b t : ℂ)) := by
  have h1 := hasSum_int_cosKernel a ht
  have h2 := hasSum_int_sinKernel b ht
  have s1 : Summable fun n : ℤ => ‖cexp (2 * π * I * a * n) * rexp (-π * n ^ 2 * t)‖ := by
    have e : ∀ n : ℤ, ‖cexp (2 * π * I * a * n) * rexp (-π * n ^ 2 * t)‖ = rexp (-π * n ^ 2 * t) := by
      intro n
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        show (2 * π * I * a * n : ℂ) = ((2 * π * a * n : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
    simp_rw [e]
    have := (hasSum_int_evenKernel 0 ht).summable
    simpa using this
  have s2 : Summable fun n : ℤ => ‖-I * n * cexp (2 * π * I * b * n) * rexp (-π * n ^ 2 * t)‖ := by
    have e : ∀ n : ℤ, ‖-I * n * cexp (2 * π * I * b * n) * rexp (-π * n ^ 2 * t)‖ =
        |(n : ℝ) * rexp (-π * n ^ 2 * t)| := by
      intro n
      rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_intCast,
        show (2 * π * I * b * n : ℂ) = ((2 * π * b * n : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one, abs_mul, abs_of_pos (Real.exp_pos _)]
    simp_rw [e]
    have := summable_abs_iff.2 (hasSum_int_oddKernel 0 ht).summable
    simpa using this
  exact h1.mul h2 (summable_mul_of_summable_norm s1 s2)

#print axioms cos_sin_product_hasSum
