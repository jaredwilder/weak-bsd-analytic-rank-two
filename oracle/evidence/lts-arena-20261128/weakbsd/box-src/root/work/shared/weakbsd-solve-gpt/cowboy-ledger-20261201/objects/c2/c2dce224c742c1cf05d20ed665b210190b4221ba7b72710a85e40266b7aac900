import Mathlib

open Real

/-- Certificate term bound with c known only to lie in a RATIONAL interval [cL, cU] (so 2π/√N never has to
    be computed exactly): positive terms use cU, negative terms use cL. Any coefficient sequence. -/
theorem head_term_lower_interval (a : ℕ → ℝ) (c cL cU : ℝ) (hL0 : 0 ≤ cL) (hcL : cL ≤ c) (hcU : c ≤ cU)
    (k n : ℕ) (hk : cU * n ≤ k) :
    (if 0 ≤ a n then a n * (1 - cU * n / k) ^ k else a n * (1 + cL * n)⁻¹) ≤ a n * exp (-(c * n)) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  split_ifs with hb
  · have h1 : (1 - cU * n / k) ^ k ≤ exp (-(cU * n)) := one_sub_div_pow_le_exp_neg hk
    have h2 : exp (-(cU * n)) ≤ exp (-(c * n)) := exp_le_exp.mpr (by nlinarith)
    exact mul_le_mul_of_nonneg_left (h1.trans h2) hb
  · have hpos : 0 < 1 + cL * n := by nlinarith
    have h1 : exp (-(c * n)) ≤ (1 + c * n)⁻¹ := by
      rw [exp_neg]; exact inv_anti₀ (by nlinarith) (by linarith [add_one_le_exp (c * n)])
    have h2 : (1 + c * n)⁻¹ ≤ (1 + cL * n)⁻¹ := inv_anti₀ hpos (by nlinarith)
    push_neg at hb
    exact mul_le_mul_of_nonpos_left (h1.trans h2) hb.le

#print axioms head_term_lower_interval
