import Mathlib

/-- The 0.531 < 1 certificate shape, any nonnegative series h: a computed head bound H over the first M terms plus a
    bound T on every partial tail beyond M, with H + T < g0, give Σ' h < g0. -/
theorem tsum_lt_of_head_tail (h : ℕ → ℝ) (hnn : ∀ n, 0 ≤ h n) (hs : Summable h) (M : ℕ) (H T g0 : ℝ)
    (hH : ∑ n ∈ Finset.range M, h n ≤ H)
    (hT : ∀ K, ∑ n ∈ Finset.range K, h (n + M) ≤ T)
    (hlt : H + T < g0) :
    ∑' n, h n < g0 := by
  rw [← hs.sum_add_tsum_nat_add M]
  have hs' : Summable (fun n => h (n + M)) := (summable_nat_add_iff M).2 hs
  have htail : ∑' n, h (n + M) ≤ T := hs'.tsum_le_of_sum_range_le hT
  linarith

#print axioms tsum_lt_of_head_tail
