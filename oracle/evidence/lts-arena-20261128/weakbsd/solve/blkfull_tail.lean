
/-- COEFFICIENTS TO L(1) > 0, any weighted block family: FE + q-series past 1/√N with term ratio |a n| e^{-c(n+1)t},
    a Hasse-type bound |a j| ≤ j+1, a rate e^{-c/√N} ≤ rU < 1 and ONE head number H with
    H + rU/(1-rU)^2 - Σ_{k≤M} k rU^k < 1 ⇒ the weighted block value is positive. The tail is closed form. -/
theorem block_value_pos_of_hasse {ι : Type*} (S : Finset ι) (w : ι → ℝ) (g : ι → ℝ → ℝ)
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
    (ha : ∀ j, |a j| ≤ j + 1)
    (hr : exp (-(c * (1 / Real.sqrt N))) ≤ rU) (hr1 : rU < 1) (M : ℕ) (H : ℝ)
    (hH : ∑ n ∈ Finset.range M, |a n| * rU ^ (n + 1) ≤ H)
    (hlt : H + (rU / (1 - rU) ^ 2 - ∑ k ∈ Finset.range (M + 1), (k : ℝ) * rU ^ k) < 1) :
    0 < ∑ i ∈ S, w i * ∫ x in Set.Ioi (0 : ℝ), g i x := by
  set r := exp (-(c * (1 / Real.sqrt N))) with hrdef
  have h0 : 0 ≤ r := (exp_pos _).le
  have hr1' : r < 1 := lt_of_le_of_lt hr hr1
  have hnorm : ‖r‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact hr1'
  have hgeo : Summable (fun k : ℕ => (k : ℝ) * r ^ k) := by
    simpa using (summable_pow_mul_geometric_of_norm_lt_one 1 hnorm)
  have hs : Summable (fun n : ℕ => |a n| * r ^ (n + 1)) := by
    have h2 : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * r ^ (n + 1)) :=
      (summable_nat_add_iff 1).2 hgeo
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (abs_nonneg _) (pow_nonneg h0 _)) (fun n => ?_) h2
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg h0 _)
    have := ha n; push_cast; linarith
  -- tail at r bounded by closed form at r, which is ≤ closed form at rU via monotonicity of the tail sum
  have hT : ∀ K, ∑ n ∈ Finset.range K, |a (n + M)| * r ^ (n + M + 1) ≤
      rU / (1 - rU) ^ 2 - ∑ k ∈ Finset.range (M + 1), (k : ℝ) * rU ^ k := by
    intro K
    have hU0 : 0 ≤ rU := le_trans h0 hr
    have base := tail_cert_of_linear_bound a rU hU0 hr1 ha M K
    refine le_trans (Finset.sum_le_sum fun n _ => ?_) base
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hr _) (abs_nonneg _)
  exact block_value_pos_of_cert S w g hi N hN hFE f hK hf a c rU hc hlead hterm hr hs M H _ hH hT hlt

#print axioms block_value_pos_of_hasse
end
