
/-- L(1) > 0 for ANY weighted block sum of a weight-2, ε = +1 kernel whose q-series first term dominates past 1/√N:
    the whole GAP′ chain (FE halving + first-term dominance + weighted integral) in one theorem. -/
theorem block_value_pos_of_dominant {ι : Type*} (S : Finset ι) (w : ι → ℝ) (g : ι → ℝ → ℝ)
    (hi : ∀ i ∈ S, MeasureTheory.IntegrableOn (g i) (Set.Ioi 0)) (N : ℝ) (hN : 0 < N)
    (hFE : ∀ t : ℝ, 0 < t →
      (∑ i ∈ S, w i * g i (1 / (N * t))) = N * t ^ 2 * ∑ i ∈ S, w i * g i t)
    (f : ℝ → ℕ → ℝ)
    (hK : ∀ t : ℝ, 1 / Real.sqrt N ≤ t → (∑ i ∈ S, w i * g i t) = ∑' n, f t n)
    (hf : ∀ t : ℝ, 1 / Real.sqrt N ≤ t → Summable (f t))
    (hsa : ∀ t : ℝ, 1 / Real.sqrt N ≤ t → Summable (fun n => |f t (n + 1)|))
    (hdom : ∀ t : ℝ, 1 / Real.sqrt N ≤ t → ∑' n, |f t (n + 1)| < f t 0) :
    0 < ∑ i ∈ S, w i * ∫ x in Set.Ioi (0 : ℝ), g i x :=
  weighted_integral_pos S w g hi
    (kernel_pos_of_dominant_qseries (fun t => ∑ i ∈ S, w i * g i t) N hN hFE f hK hf hsa hdom)

#print axioms block_value_pos_of_dominant
