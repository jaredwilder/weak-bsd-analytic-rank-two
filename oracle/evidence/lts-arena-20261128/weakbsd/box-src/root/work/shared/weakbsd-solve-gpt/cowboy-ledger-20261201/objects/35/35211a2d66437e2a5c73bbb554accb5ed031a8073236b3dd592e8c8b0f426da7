import Mathlib

open Real

/-- Dominance is monotone in t, any coefficient sequence g and rate c > 0: if the tail Σ |g(n+1)| e^{-c(n+1)t0}
    is below g 0 at ONE point t0, it is below g 0 for every t ≥ t0. Turns hdom into the single measured number
    (0.531 < 1 at t0 = 1/√288 for y^2 = x^3 - 9x). -/
theorem dominance_mono (g : ℕ → ℝ) (c t0 t : ℝ) (hc : 0 < c) (ht : t0 ≤ t)
    (hs : Summable (fun n : ℕ => |g (n + 1)| * exp (-(c * (n + 1) * t0))))
    (h0 : ∑' n : ℕ, |g (n + 1)| * exp (-(c * (n + 1) * t0)) < g 0) :
    ∑' n : ℕ, |g (n + 1)| * exp (-(c * (n + 1) * t)) < g 0 := by
  have hle : ∀ n : ℕ, |g (n + 1)| * exp (-(c * (n + 1) * t)) ≤ |g (n + 1)| * exp (-(c * (n + 1) * t0)) := by
    intro n
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply exp_le_exp.mpr
    have : 0 ≤ c * ((n : ℝ) + 1) := by positivity
    nlinarith
  have hs' : Summable (fun n : ℕ => |g (n + 1)| * exp (-(c * (n + 1) * t))) :=
    Summable.of_nonneg_of_le (fun n => mul_nonneg (abs_nonneg _) (exp_pos _).le) hle hs
  exact lt_of_le_of_lt (hs'.tsum_le_tsum hle hs) h0

#print axioms dominance_mono
