
/-- GAP′ in one theorem, any weight-2 ε = +1 kernel: if for every t ≥ 1/√N the kernel is a q-series whose first
    term dominates the absolute tail, the kernel is positive on all of (0, ∞). -/
theorem kernel_pos_of_dominant_qseries (K : ℝ → ℝ) (N : ℝ) (hN : 0 < N)
    (hFE : ∀ t : ℝ, 0 < t → K (1 / (N * t)) = N * t ^ 2 * K t)
    (f : ℝ → ℕ → ℝ)
    (hK : ∀ t : ℝ, 1 / Real.sqrt N ≤ t → K t = ∑' n, f t n)
    (hf : ∀ t : ℝ, 1 / Real.sqrt N ≤ t → Summable (f t))
    (hsa : ∀ t : ℝ, 1 / Real.sqrt N ≤ t → Summable (fun n => |f t (n + 1)|))
    (hdom : ∀ t : ℝ, 1 / Real.sqrt N ≤ t → ∑' n, |f t (n + 1)| < f t 0) :
    ∀ t : ℝ, 0 < t → 0 < K t :=
  pos_of_fe_half K N hN hFE (fun t ht => by
    rw [hK t ht]; exact tsum_pos_of_first_dominates (f t) (hf t ht) (hsa t ht) (hdom t ht))

#print axioms kernel_pos_of_dominant_qseries
