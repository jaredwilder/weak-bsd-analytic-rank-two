import Mathlib

/-- GAP′ halving, any kernel with a weight-2, ε = +1 functional equation K(1/(N t)) = N t^2 K(t):
    positivity on [1/√N, ∞) gives positivity on all of (0, ∞). Only the large-t side must be proven. -/
theorem pos_of_fe_half (K : ℝ → ℝ) (N : ℝ) (hN : 0 < N)
    (hFE : ∀ t : ℝ, 0 < t → K (1 / (N * t)) = N * t ^ 2 * K t)
    (hpos : ∀ t : ℝ, 1 / Real.sqrt N ≤ t → 0 < K t) :
    ∀ t : ℝ, 0 < t → 0 < K t := by
  intro t ht
  by_cases h : 1 / Real.sqrt N ≤ t
  · exact hpos t h
  · push_neg at h
    have hs : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN
    set u := 1 / (N * t) with hu
    have hu0 : 0 < u := by positivity
    have huN : 1 / Real.sqrt N ≤ u := by
      rw [hu, div_le_div_iff₀ hs (by positivity)]
      have hsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN.le
      have : t * Real.sqrt N < 1 := by
        rw [lt_div_iff₀ hs] at h; linarith
      nlinarith
    have hKu := hpos u huN
    have hback : 1 / (N * u) = t := by
      rw [hu]; field_simp
    have := hFE u hu0
    rw [hback] at this
    rw [this]
    positivity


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
