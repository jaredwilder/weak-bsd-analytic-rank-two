import Mathlib

open Real

/-- GAP-1 certificate term bound, any coefficient sequence: positive terms use (1 - x/k)^k ≤ e^{-x}
    (valid for x ≤ k, stays positive - measured: keeps the E9 head at 1.36-1.48 vs the naive bound going
    negative), negative terms use e^{-x} ≤ 1/(1+x). -/
theorem head_term_lower_seq (a : ℕ → ℝ) (c : ℝ) (hc : 0 ≤ c) (k n : ℕ) (hk : c * n ≤ k) :
    (if 0 ≤ a n then a n * (1 - c * n / k) ^ k else a n * (1 + c * n)⁻¹) ≤ a n * exp (-(c * n)) := by
  have hx : 0 ≤ c * n := mul_nonneg hc (Nat.cast_nonneg n)
  split_ifs with hb
  · exact mul_le_mul_of_nonneg_left (one_sub_div_pow_le_exp_neg hk) hb
  · have h1 : 0 < 1 + c * n := by linarith
    have hinv : exp (-(c * n)) ≤ (1 + c * n)⁻¹ := by
      rw [exp_neg]; exact inv_anti₀ h1 (by linarith [add_one_le_exp (c * n)])
    push_neg at hb
    exact mul_le_mul_of_nonpos_left hinv hb.le

#print axioms head_term_lower_seq
