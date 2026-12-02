
/-- /solve step 9: THE W1' INTERCHANGE (frozen open lemma of the kernel certificate). For a q-series kernel
F(x) = Σ a_k e^{-c k x} with |a_k| ≤ k, the tail integral is the termwise sum, so T_n is a convergent series of
terms each bounded by exp_log_tail_le. -/
theorem tail_integral_tsum {a : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (ha : ∀ k, |a k| ≤ k) :
    ∫ x in Ioi (1 : ℝ), Real.log x * ∑' k : ℕ, a k * exp (-(c * k * x)) =
      ∑' k : ℕ, a k * ∫ x in Ioi (1 : ℝ), exp (-((c * k) * x)) * Real.log x := by
  sorry
