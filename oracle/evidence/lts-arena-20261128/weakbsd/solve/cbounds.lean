import Mathlib

open Real

/-- Rational enclosure of the certificate decay rate c = 2π/√N for ANY conductor in a family Nf,
    from rational square bounds sL^2 ≤ N ≤ sU^2 and Mathlib's 6-digit π bounds. Feeds
    head_term_lower_interval with no transcendental arithmetic left. -/
theorem decay_rate_bounds (Nf : ℕ → ℝ) (i : ℕ) (sL sU : ℝ) (hsL : 0 < sL)
    (hL : sL ^ 2 ≤ Nf i) (hU : Nf i ≤ sU ^ 2) (hsU : 0 < sU) :
    2 * 3.141592 / sU ≤ 2 * π / Real.sqrt (Nf i) ∧ 2 * π / Real.sqrt (Nf i) ≤ 2 * 3.141593 / sL := by
  have hN0 : 0 ≤ Nf i := le_trans (sq_nonneg _) hL
  have hsqL : sL ≤ Real.sqrt (Nf i) := Real.le_sqrt_of_sq_le hL
  have hsqU : Real.sqrt (Nf i) ≤ sU := by
    rw [show sU = Real.sqrt (sU ^ 2) by rw [Real.sqrt_sq hsU.le]]
    exact Real.sqrt_le_sqrt hU
  have hsqpos : 0 < Real.sqrt (Nf i) := lt_of_lt_of_le hsL hsqL
  have hpi1 : (3.141592 : ℝ) < π := Real.pi_gt_d6
  have hpi2 : π < 3.141593 := Real.pi_lt_d6
  constructor
  · rw [div_le_div_iff₀ hsU hsqpos]
    nlinarith
  · rw [div_le_div_iff₀ hsqpos hsL]
    nlinarith

#print axioms decay_rate_bounds
