
open IsDedekindDomain IsDiscreteValuationRing

section notgood
variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- NO integral model C•W with unit discriminant, when v(Δ) = exp(-12), v(c₄) = exp(-6), v 2 = exp(-1), v 3 = 1. -/
theorem no_good_model_of_12_6 (W : WeierstrassCurve K)
    (hΔ : HeightOneSpectrum.valuation K (maximalIdeal R) W.Δ = exp (-12 : ℤ))
    (hc : HeightOneSpectrum.valuation K (maximalIdeal R) W.c₄ = exp (-6 : ℤ))
    (h2 : HeightOneSpectrum.valuation K (maximalIdeal R) 2 = exp (-1 : ℤ))
    (h3 : HeightOneSpectrum.valuation K (maximalIdeal R) 3 = 1)
    (C : WeierstrassCurve.VariableChange K) (hI : WeierstrassCurve.IsIntegral R (C • W))
    (hg : HeightOneSpectrum.valuation K (maximalIdeal R) (C • W).Δ = 1) : False := by
  set v := HeightOneSpectrum.valuation K (maximalIdeal R) with hv
  set x := v (C.u⁻¹ : Kˣ) with hxdef
  have hx12 : x ^ 12 = exp (12 : ℤ) := by
    rw [WeierstrassCurve.variableChange_Δ, map_mul, map_pow, hΔ] at hg
    have e : exp (-12 : ℤ) * exp (12 : ℤ) = (1 : ℤᵐ⁰) := by rw [← WithZero.exp_add]; simp
    calc x ^ 12 = x ^ 12 * (exp (-12 : ℤ) * exp (12 : ℤ)) := by rw [e, mul_one]
      _ = exp (12 : ℤ) := by rw [← mul_assoc, hg, one_mul]
  have hx : x = exp (1 : ℤ) := by
    rcases eq_or_ne x 0 with h0 | h0
    · rw [h0, zero_pow (by norm_num)] at hx12; exact absurd hx12.symm WithZero.exp_ne_zero
    · rw [← WithZero.exp_log h0] at hx12 ⊢
      rw [← WithZero.exp_nsmul] at hx12
      have := WithZero.exp_injective hx12
      simp at this
      congr 1
  have hc' : v (C • W).c₄ = exp (-2 : ℤ) := by
    rw [WeierstrassCurve.variableChange_c₄, map_mul, map_pow, hc]
    show x ^ 4 * exp (-6 : ℤ) = exp (-2 : ℤ)
    rw [hx, ← WithZero.exp_nsmul, ← WithZero.exp_add]; norm_num
  obtain ⟨Wi, hWi⟩ := hI.integral
  have ha : ∀ r : R, v (algebraMap R K r) ≤ 1 := fun r => HeightOneSpectrum.valuation_le_one _ r
  have e1 : (C • W).a₁ = algebraMap R K Wi.a₁ := by rw [hWi]; rfl
  have e2 : (C • W).a₂ = algebraMap R K Wi.a₂ := by rw [hWi]; rfl
  have e3 : (C • W).a₃ = algebraMap R K Wi.a₃ := by rw [hWi]; rfl
  have e4 : (C • W).a₄ = algebraMap R K Wi.a₄ := by rw [hWi]; rfl
  exact kraus_parity_core v h2 h3 (C • W).a₁ (C • W).a₂ (C • W).a₃ (C • W).a₄
    (by rw [e1]; exact ha _) (by rw [e2]; exact ha _) (by rw [e3]; exact ha _) (by rw [e4]; exact ha _) hc'

/-- GENERAL: v(Δ) = exp(-12), v(c₄) = exp(-6) at a 2-adic place ⇒ Mathlib's minimal model is NOT good there. -/
theorem not_hasGoodReduction_minimal_of_12_6 (W : WeierstrassCurve K)
    (hΔ : HeightOneSpectrum.valuation K (maximalIdeal R) W.Δ = exp (-12 : ℤ))
    (hc : HeightOneSpectrum.valuation K (maximalIdeal R) W.c₄ = exp (-6 : ℤ))
    (h2 : HeightOneSpectrum.valuation K (maximalIdeal R) 2 = exp (-1 : ℤ))
    (h3 : HeightOneSpectrum.valuation K (maximalIdeal R) 3 = 1) :
    ¬ (W.minimal R).HasGoodReduction R := by
  intro h
  exact no_good_model_of_12_6 R W hΔ hc h2 h3 (W.exists_isMinimal R).choose
    (by exact (inferInstance : WeierstrassCurve.IsIntegral R (W.minimal R))) h.goodReduction
end notgood

#print axioms not_hasGoodReduction_minimal_of_12_6
