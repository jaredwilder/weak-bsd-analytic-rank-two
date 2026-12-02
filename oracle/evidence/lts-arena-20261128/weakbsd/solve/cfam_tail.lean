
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
