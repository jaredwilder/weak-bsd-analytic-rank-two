
/-- THE GAP′ PIPELINE, any weighted block family: FE + q-series past 1/√N whose terms obey
    |f t (n+1)| ≤ |a n| e^{-c(n+1)t} · f t 0, plus ONE rational certificate (head at rU ≥ e^{-c/√N} + tail < 1)
    ⇒ the weighted block value is positive. Every analytic input except the certificate is structural. -/
theorem block_value_pos_of_cert {ι : Type*} (S : Finset ι) (w : ι → ℝ) (g : ι → ℝ → ℝ)
    (hi : ∀ i ∈ S, MeasureTheory.IntegrableOn (g i) (Set.Ioi 0)) (N : ℝ) (hN : 0 < N)
    (hFE : ∀ t : ℝ, 0 < t →
      (∑ i ∈ S, w i * g i (1 / (N * t))) = N * t ^ 2 * ∑ i ∈ S, w i * g i t)
    (f : ℝ → ℕ → ℝ)
    (hK : ∀ t : ℝ, 1 / Real.sqrt N ≤ t → (∑ i ∈ S, w i * g i t) = ∑' n, f t n)
    (hf : ∀ t : ℝ, 1 / Real.sqrt N ≤ t → Summable (f t))
    (a : ℕ → ℝ) (c rU : ℝ) (hc : 0 < c)
    (hlead : ∀ t : ℝ, 1 / Real.sqrt N ≤ t → 0 < f t 0)
    (hterm : ∀ t : ℝ, 1 / Real.sqrt N ≤ t → ∀ n : ℕ,
      |f t (n + 1)| ≤ |a n| * exp (-(c * (n + 1) * t)) * f t 0)
    (hr : exp (-(c * (1 / Real.sqrt N))) ≤ rU)
    (hs : Summable (fun n : ℕ => |a n| * exp (-(c * (1 / Real.sqrt N))) ^ (n + 1))) (M : ℕ) (H T : ℝ)
    (hH : ∑ n ∈ Finset.range M, |a n| * rU ^ (n + 1) ≤ H)
    (hT : ∀ K, ∑ n ∈ Finset.range K, |a (n + M)| * exp (-(c * (1 / Real.sqrt N))) ^ (n + M + 1) ≤ T)
    (hlt : H + T < 1) :
    0 < ∑ i ∈ S, w i * ∫ x in Set.Ioi (0 : ℝ), g i x := by
  have hcert := hdom_of_rational_cert a c (1 / Real.sqrt N) rU 1 hc hr hs M H T hH hT hlt
  have hexp_s : ∀ t : ℝ, 1 / Real.sqrt N ≤ t →
      Summable (fun n : ℕ => |a n| * exp (-(c * (n + 1) * t))) := by
    intro t ht
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (abs_nonneg _) (exp_pos _).le) (fun n => ?_) hs
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rw [← Real.exp_nat_mul]
    apply exp_le_exp.mpr
    push_cast
    have : 0 ≤ c * ((n : ℝ) + 1) := by positivity
    nlinarith
  have hsa : ∀ t : ℝ, 1 / Real.sqrt N ≤ t → Summable (fun n => |f t (n + 1)|) := by
    intro t ht
    exact Summable.of_nonneg_of_le (fun n => abs_nonneg _) (hterm t ht)
      ((hexp_s t ht).mul_right (f t 0))
  refine block_value_pos_of_dominant S w g hi N hN hFE f hK hf hsa ?_
  intro t ht
  have h1 : ∑' n, |f t (n + 1)| ≤ ∑' n : ℕ, |a n| * exp (-(c * (n + 1) * t)) * f t 0 :=
    (hsa t ht).tsum_le_tsum (hterm t ht) ((hexp_s t ht).mul_right (f t 0))
  rw [tsum_mul_right] at h1
  have h2 := hcert t ht
  have h0 := hlead t ht
  calc ∑' n, |f t (n + 1)| ≤ (∑' n : ℕ, |a n| * exp (-(c * (n + 1) * t))) * f t 0 := h1
    _ < 1 * f t 0 := mul_lt_mul_of_pos_right h2 h0
    _ = f t 0 := one_mul _

#print axioms block_value_pos_of_cert
end
