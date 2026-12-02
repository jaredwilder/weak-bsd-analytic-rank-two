import Mathlib

/-- GAP′ large-t engine, any real series: the first term beats the absolute sum of all later terms ⇒ the series
    is positive. With f n = a_{n+1} e^{-2π(n+1)y}: measured Σ_{n≥2}|a_n| e^{-2π(n-1)y0} = 0.531 < 1 at y0 = 1/√288. -/
theorem tsum_pos_of_first_dominates (f : ℕ → ℝ) (hf : Summable f)
    (hsa : Summable (fun n => |f (n + 1)|)) (hdom : ∑' n, |f (n + 1)| < f 0) :
    0 < ∑' n, f n := by
  rw [hf.tsum_eq_zero_add]
  have h1 : |∑' n, f (n + 1)| ≤ ∑' n, |f (n + 1)| := by
    simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (f := fun n => f (n + 1))
      (by simpa [Real.norm_eq_abs] using hsa)
  have h2 := neg_abs_le (∑' n, f (n + 1))
  linarith

#print axioms tsum_pos_of_first_dominates
