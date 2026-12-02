
/-- The assembled L(1) certificate, any coefficient sequence b: if the RATIONAL per-term lower bounds
    (c known only in [cL, cU]) over the first N terms beat the tail bound T, the series Σ b n e^{-cn} is positive. -/
theorem cert_series_pos (b : ℕ → ℝ) (c cL cU : ℝ) (hL0 : 0 ≤ cL) (hcL : cL ≤ c) (hcU : c ≤ cU)
    (hs : Summable (fun n => b n * Real.exp (-(c * n)))) (N k : ℕ) (hk : ∀ n < N, cU * n ≤ k) (T : ℝ)
    (htail : ∀ M, ∑ i ∈ Finset.range M, |b (i + N) * Real.exp (-(c * ((i + N : ℕ) : ℝ)))| ≤ T)
    (hcert : T < ∑ n ∈ Finset.range N,
        (if 0 ≤ b n then b n * (1 - cU * n / k) ^ k else b n * (1 + cL * n)⁻¹)) :
    0 < ∑' n, b n * Real.exp (-(c * n)) := by
  refine tsum_pos_of_head_tail _ hs N T (fun M => by simpa using htail M) ?_
  exact head_gt_of_lower (Finset.range N) _ _ T
    (fun n hn => head_term_lower_interval b c cL cU hL0 hcL hcU k n (hk n (Finset.mem_range.1 hn))) hcert

#print axioms cert_series_pos
