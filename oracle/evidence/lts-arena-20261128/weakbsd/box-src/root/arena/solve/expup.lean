import Mathlib

open Real

/-- Rational-friendly UPPER bound on e^{-x} for the certificate tail T, any family of rates f:
    e^{-x} ≤ 1 / (1 + x/k)^k for x ≥ 0 (tight as k grows; e.g. turns e^{-cN} into a rational). -/
theorem exp_neg_le_inv_pow (f : ℕ → ℝ) (i k : ℕ) (hx : 0 ≤ f i) (hk : 0 < k) :
    exp (-(f i)) ≤ ((1 + f i / k) ^ k)⁻¹ := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hbase : 0 ≤ 1 + f i / k := by positivity
  have h1 : 1 + f i / k ≤ exp (f i / k) := by linarith [add_one_le_exp (f i / k)]
  have h2 : (1 + f i / k) ^ k ≤ exp (f i / k) ^ k := pow_le_pow_left₀ hbase h1 k
  have h3 : exp (f i / k) ^ k = exp (f i) := by
    rw [← exp_nat_mul]; congr 1; field_simp
  rw [h3] at h2
  have hpos : 0 < (1 + f i / k) ^ k := by positivity
  rw [exp_neg]
  exact inv_anti₀ hpos h2

#print axioms exp_neg_le_inv_pow
