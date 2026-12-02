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


/-- Decay-rate enclosure for the WHOLE odd congruent family at once: conductor N_n = 32 n^2 gives
    c_n = 2π/√(32 n^2) ∈ [2·3.141592/(5.6569 n), 2·3.141593/(5.6568 n)] for every n ≥ 1. -/
theorem congruent_decay_bounds (Nf : ℕ → ℝ) (hNf : ∀ n, Nf n = 32 * (n : ℝ) ^ 2) (n : ℕ) (hn : 1 ≤ n) :
    2 * 3.141592 / (5.6569 * n) ≤ 2 * π / Real.sqrt (Nf n) ∧
      2 * π / Real.sqrt (Nf n) ≤ 2 * 3.141593 / (5.6568 * n) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hL : (5.6568 * (n : ℝ)) ^ 2 ≤ Nf n := by rw [hNf]; nlinarith
  have hU : Nf n ≤ (5.6569 * (n : ℝ)) ^ 2 := by rw [hNf]; nlinarith
  exact decay_rate_bounds Nf n _ _ (by positivity) hL hU (by positivity)

#print axioms congruent_decay_bounds
