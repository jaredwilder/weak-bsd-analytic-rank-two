/-- LC29: GALOIS-FIXED FORM. If the ratio z / a (a a nonzero real) is fixed by every field automorphism of ℂ,
written without division as g(z)·a = z·g(a), then Re z is a rational multiple of a. -/
theorem re_rat_of_galois_fixed (z : ℂ) (a : ℝ) (ha : a ≠ 0)
    (h : ∀ g : ℂ ≃+* ℂ, g z * (a : ℂ) = z * g (a : ℂ)) : ∃ q : ℚ, z.re = (q : ℝ) * a := by
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  obtain ⟨q, hq⟩ := OAI.NumberTheory.ShaFiniteness.exists_rat_of_fixed (z := z / (a : ℂ)) (fun g => by
    have hga : g (a : ℂ) ≠ 0 := by
      intro h0
      rw [map_eq_zero_iff g g.injective] at h0
      exact haC h0
    rw [map_div₀, div_eq_div_iff hga haC]
    exact h g)
  have h1 : z = (q : ℂ) * (a : ℂ) := by rw [hq, div_mul_cancel₀ _ haC]
  have e : z = (((q : ℝ) * a : ℝ) : ℂ) := by
    rw [h1]; simp
  exact ⟨q, by rw [e, Complex.ofReal_re]⟩
