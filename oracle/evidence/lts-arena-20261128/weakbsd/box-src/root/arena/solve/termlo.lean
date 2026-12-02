import Mathlib

open Real

/-- Rational-friendly lower bound for one head term b · e^{-x}, any real b and x ≥ 0:
    b ≥ 0 uses e^{-x} ≥ 1 - x; b < 0 uses e^{-x} ≤ 1/(1+x). -/
theorem term_lower (b x : ℝ) (hx : 0 ≤ x) :
    (if 0 ≤ b then b * (1 - x) else b * (1 + x)⁻¹) ≤ b * exp (-x) := by
  split_ifs with hb
  · have h : 1 - x ≤ exp (-x) := by linarith [add_one_le_exp (-x)]
    exact mul_le_mul_of_nonneg_left h hb
  · have h1 : 0 < 1 + x := by linarith
    have hinv : exp (-x) ≤ (1 + x)⁻¹ := by
      rw [exp_neg]; exact inv_anti₀ h1 (by linarith [add_one_le_exp x])
    push_neg at hb
    exact mul_le_mul_of_nonpos_left hinv hb.le

#print axioms term_lower
