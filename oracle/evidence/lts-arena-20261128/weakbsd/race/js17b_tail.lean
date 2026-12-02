
theorem csqrt_sq' {w : ℂ} (hw : w ≠ 0) : sqrt w ^ 2 = w := by
  rw [sqrt_eq_exp hw, ← exp_nat_mul]
  push_cast
  ring_nf
  exact exp_log hw

/-- 32a's form g(z) = η(4z)²η(8z)² is a W_32 eigenform: g(-1/(32z)) = -32 z² g(z), the Fricke sign that is the
functional equation of L(32a, s). -/
theorem fricke_32a (z : ℂ) (hz : 0 < z.im) :
    η (4 * (-1 / (32 * z))) ^ 2 * η (8 * (-1 / (32 * z))) ^ 2 =
      -(32 * z ^ 2) * (η (4 * z) ^ 2 * η (8 * z) ^ 2) := by
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have h4 : (4 : ℂ) * (-1 / (32 * z)) = -1 / (8 * z) := by field_simp; ring
  have h8 : (8 : ℂ) * (-1 / (32 * z)) = -1 / (4 * z) := by field_simp; ring
  have e8 := eta_neg_inv_mul 8 (by norm_num) z hz
  have e4 := eta_neg_inv_mul 4 (by norm_num) z hz
  push_cast at e8 e4
  rw [h4, h8, e8, e4]
  have h8z : (8 : ℂ) * z ≠ 0 := mul_ne_zero (by norm_num) hz0
  have h4z : (4 : ℂ) * z ≠ 0 := mul_ne_zero (by norm_num) hz0
  simp only [mul_pow, inv_pow, csqrt_sq' I_ne_zero, csqrt_sq' h8z, csqrt_sq' h4z, Complex.inv_I]
  ring_nf
  simp only [Complex.I_sq]
  ring

#print axioms fricke_32a
