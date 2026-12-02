import Mathlib

/-- Rationalising the dominance head, any coefficients a: the head Σ_{n<M} |a n| r^n only grows when r is
    replaced by a rational upper bound rU ≥ r ≥ 0 (here r = e^{-2π/√288} ≤ rU from exp_neg_le_inv_pow). -/
theorem head_mono_rate (a : ℕ → ℝ) (r rU : ℝ) (h0 : 0 ≤ r) (hr : r ≤ rU) (M : ℕ) :
    ∑ n ∈ Finset.range M, |a n| * r ^ n ≤ ∑ n ∈ Finset.range M, |a n| * rU ^ n := by
  apply Finset.sum_le_sum
  intro n _
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hr n) (abs_nonneg _)

#print axioms head_mono_rate
