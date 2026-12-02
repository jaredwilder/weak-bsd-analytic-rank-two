import FormalConjectures.WeakBSDPriv.E32Close
/-! GAP A piece 8: the g-side (dual) theta product as ONE double lattice sum, in exponential form:
cosKernel(a)·sinKernel(b) at t = Σ_{m,n} e(am)·(−i n)e(bn)·e^{−π(m²+n²)t}. -/

open HurwitzZeta Real Complex

theorem cos_terms_norm_summable (a : ℝ) {t : ℝ} (ht : 0 < t) :
    Summable fun n : ℤ => ‖cexp (2 * π * I * a * n) * rexp (-π * n ^ 2 * t)‖ := by
  have h := summable_abs_iff.2 (hasSum_int_evenKernel 0 ht).summable
  refine h.congr (fun n => ?_)
  rw [norm_mul, Complex.norm_exp]
  have : (2 * ↑π * I * ↑a * ↑n : ℂ).re = 0 := by simp
  rw [this, Real.exp_zero, one_mul, Complex.norm_real, Real.norm_eq_abs]
  simp

theorem sin_terms_norm_summable (b : ℝ) {t : ℝ} (ht : 0 < t) :
    Summable fun n : ℤ => ‖-I * n * cexp (2 * π * I * b * n) * rexp (-π * n ^ 2 * t)‖ := by
  have h := summable_abs_iff.2 (hasSum_int_oddKernel 0 ht).summable
  refine h.congr (fun n => ?_)
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp]
  have : (2 * ↑π * I * ↑b * ↑n : ℂ).re = 0 := by simp
  rw [this, Real.exp_zero, mul_one, Complex.norm_real, Real.norm_eq_abs, norm_neg, Complex.norm_I, one_mul,
    Complex.norm_intCast]
  simp [abs_mul]

theorem dual_product_hasSum (a b : ℝ) {t : ℝ} (ht : 0 < t) :
    HasSum (fun mn : ℤ × ℤ => (cexp (2 * π * I * a * mn.1) * rexp (-π * mn.1 ^ 2 * t)) *
        (-I * mn.2 * cexp (2 * π * I * b * mn.2) * rexp (-π * mn.2 ^ 2 * t)))
      ((cosKernel a t : ℂ) * (sinKernel b t : ℂ)) := by
  have hs := summable_mul_of_summable_norm (cos_terms_norm_summable a ht) (sin_terms_norm_summable b ht)
  have H := HasSum.mul (hasSum_int_cosKernel a ht) (hasSum_int_sinKernel b ht) hs
  exact H

#print axioms dual_product_hasSum
