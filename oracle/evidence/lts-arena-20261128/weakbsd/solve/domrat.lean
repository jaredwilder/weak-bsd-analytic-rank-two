import Mathlib

/-- Rational dominance certificate, any coefficients a: with 0 ≤ r ≤ rU, a head over M terms bounded at the
    rational rate rU by H, all partial tails beyond M bounded by T, and H + T < g0, the full series
    Σ' |a n| r^n is below g0. One finite certificate gives the hdom input of block_value_pos_of_dominant. -/
theorem dominance_of_rational_rate (a : ℕ → ℝ) (r rU : ℝ) (h0 : 0 ≤ r) (hr : r ≤ rU)
    (hs : Summable (fun n => |a n| * r ^ n)) (M : ℕ) (H T g0 : ℝ)
    (hH : ∑ n ∈ Finset.range M, |a n| * rU ^ n ≤ H)
    (hT : ∀ K, ∑ n ∈ Finset.range K, |a (n + M)| * r ^ (n + M) ≤ T)
    (hlt : H + T < g0) :
    ∑' n, |a n| * r ^ n < g0 := by
  have hhead : ∑ n ∈ Finset.range M, |a n| * r ^ n ≤ H := by
    refine le_trans (Finset.sum_le_sum fun n _ => ?_) hH
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hr n) (abs_nonneg _)
  rw [← hs.sum_add_tsum_nat_add M]
  have hs' : Summable (fun n => |a (n + M)| * r ^ (n + M)) := (summable_nat_add_iff M).2 hs
  have htail : ∑' n, |a (n + M)| * r ^ (n + M) ≤ T := hs'.tsum_le_of_sum_range_le hT
  linarith

#print axioms dominance_of_rational_rate
