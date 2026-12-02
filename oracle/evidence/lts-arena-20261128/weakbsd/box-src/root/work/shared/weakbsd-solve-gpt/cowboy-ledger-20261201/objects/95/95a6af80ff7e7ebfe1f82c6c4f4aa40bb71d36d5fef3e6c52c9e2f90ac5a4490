import FormalConjectures.Millennium.BSD
/-! /solve#5 TAKE IT: two minimal models of the same curve have the same discriminant valuation,
hence the same reduction type (Good / Multiplicative / Additive read v(Δ), v(c₄) only). -/
open WeierstrassCurve IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum

theorem val_Δ_eq_of_isMinimal (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (M : WeierstrassCurve K) (D : VariableChange K) [hM : IsMinimal R M] [hDM : IsMinimal R (D • M)] :
    valuation K (maximalIdeal R) (D • M).Δ = valuation K (maximalIdeal R) M.Δ := by
  have e : valuation_Δ_aux R (D • M) = valuation_Δ_aux R M := by
    have h1 := hM.val_Δ_maximal
    have h2 := hDM.val_Δ_maximal
    rcases le_total (valuation_Δ_aux R M) (valuation_Δ_aux R (D • M)) with h | h
    · have hI : IsIntegral R (D • M) := inferInstance
      have := h1.2 (j := D) hI (by simpa only [one_smul] using h)
      simp only [one_smul] at this
      exact le_antisymm this h
    · have hI : IsIntegral R (D⁻¹ • (D • M)) := by rw [inv_smul_smul]; infer_instance
      have := h2.2 (j := D⁻¹) hI (by simpa only [one_smul, inv_smul_smul] using h)
      simp only [one_smul, inv_smul_smul] at this
      exact le_antisymm h this
  have := congrArg Subtype.val e
  rwa [valuation_Δ_aux_eq_of_isIntegral, valuation_Δ_aux_eq_of_isIntegral] at this

#print axioms val_Δ_eq_of_isMinimal
