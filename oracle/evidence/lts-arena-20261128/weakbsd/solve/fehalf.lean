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

#print axioms pos_of_fe_half
