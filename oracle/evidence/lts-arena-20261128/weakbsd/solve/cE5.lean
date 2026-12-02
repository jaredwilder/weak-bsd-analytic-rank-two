import Mathlib

/-- The E_5 rate c = 2π/√800 (conductor 800) lies in [0.2221, 0.2222] - the c-hypotheses of rank_one_of_E5_pattern. -/
theorem cE5_bounds :
    (2221 / 10000 : ℝ) ≤ 2 * Real.pi / Real.sqrt 800 ∧ 2 * Real.pi / Real.sqrt 800 ≤ 2222 / 10000 := by
  have hs1 : (28284 / 1000 : ℝ) ≤ Real.sqrt 800 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hs2 : Real.sqrt 800 ≤ 28285 / 1000 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hp1 := Real.pi_gt_d6
  have hp2 := Real.pi_lt_d6
  have hs0 : 0 < Real.sqrt 800 := by positivity
  constructor
  · rw [le_div_iff₀ hs0]; nlinarith
  · rw [div_le_iff₀ hs0]; nlinarith

#print axioms cE5_bounds
