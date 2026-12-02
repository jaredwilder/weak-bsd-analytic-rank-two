import Mathlib

open Real

/-- The hs input of the close machine, for ANY bounded coefficient sequence: Σ b n e^{-cn} is summable
    for c > 0 (dominated by B · (e^{-c})^n). For L(1) series b n = 2 a n / n with |a n| ≤ d(n)√n ≤ n·const. -/
theorem summable_decay (b : ℕ → ℝ) (B c : ℝ) (hc : 0 < c) (hb : ∀ n, |b n| ≤ B) :
    Summable (fun n => b n * exp (-(c * n))) := by
  have hr0 : 0 ≤ exp (-c) := (exp_pos _).le
  have hr1 : exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hg : Summable (fun n : ℕ => B * exp (-c) ^ n) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left B
  refine Summable.of_norm_bounded hg (fun n => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _), ← exp_nat_mul]
  have : -(c * n) = n * -c := by ring
  rw [this]
  exact mul_le_mul_of_nonneg_right (hb n) (exp_pos _).le

#print axioms summable_decay
