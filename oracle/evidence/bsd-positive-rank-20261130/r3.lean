import Mathlib
open Real
/-! /solve (third BSD session) step 3 (/jspace): kernel positivity, the far half. A q-series kernel
f(x) = Σ aₙ e^{-n x} with a₀ = 0, a₁ = 1 is positive as soon as the tail is dominated:
if Σ_{n≥2} |aₙ| e^{-n x} < e^{-x} then f(x) > 0. -/

theorem qseries_pos_of_tail {a : ℕ → ℝ} (ha1 : a 1 = 1) (ha0 : a 0 = 0) {x : ℝ}
    (hsum : Summable (fun n => |a n| * exp (-(n : ℝ) * x)))
    (htail : ∑' n : ℕ, |a (n + 2)| * exp (-((n + 2 : ℕ) : ℝ) * x) < exp (-x)) :
    0 < ∑' n, a n * exp (-(n : ℝ) * x) := by
  have hs : Summable (fun n => a n * exp (-(n : ℝ) * x)) :=
    Summable.of_norm (by simpa [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)] using hsum)
  rw [← hs.sum_add_tsum_nat_add 2]
  have habs : Summable (fun n : ℕ => |a (n + 2)| * exp (-((n + 2 : ℕ) : ℝ) * x)) :=
    (summable_nat_add_iff 2).mpr hsum
  have hs2 : Summable (fun n : ℕ => a (n + 2) * exp (-((n + 2 : ℕ) : ℝ) * x)) :=
    (summable_nat_add_iff 2).mpr hs
  have hle : -(∑' n : ℕ, |a (n + 2)| * exp (-((n + 2 : ℕ) : ℝ) * x)) ≤
      ∑' n : ℕ, a (n + 2) * exp (-((n + 2 : ℕ) : ℝ) * x) := by
    rw [← tsum_neg]
    refine Summable.tsum_le_tsum (fun n => ?_) habs.neg hs2
    have h1 := neg_abs_le (a (n + 2))
    have he := exp_pos (-((n + 2 : ℕ) : ℝ) * x)
    nlinarith
  have h01 : ∑ i ∈ Finset.range 2, a i * exp (-(i : ℝ) * x) = exp (-x) := by
    simp [Finset.sum_range_succ, ha0, ha1]
  rw [h01]
  linarith
