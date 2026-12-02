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

theorem val_u_eq_one_of_isMinimal (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (M : WeierstrassCurve K) (D : VariableChange K) [IsMinimal R M] [IsMinimal R (D • M)]
    (hΔ : M.Δ ≠ 0) :
    valuation K (maximalIdeal R) ((D.u⁻¹ : Kˣ) : K) = 1 := by
  have h := val_Δ_eq_of_isMinimal R M D
  rw [variableChange_Δ, map_mul, map_pow] at h
  set v := valuation K (maximalIdeal R) ((D.u⁻¹ : Kˣ) : K)
  have hne : valuation K (maximalIdeal R) M.Δ ≠ 0 := by simpa using hΔ
  have h12 : v ^ 12 = 1 := by
    have := mul_right_cancel₀ hne (h.trans (one_mul _).symm)
    exact this
  rcases lt_trichotomy v 1 with hl | he | hg
  · exact absurd h12 (ne_of_lt (pow_lt_one₀ zero_le' hl (by norm_num)))
  · exact he
  · exact absurd h12 (ne_of_gt (one_lt_pow₀ hg (by norm_num)))

theorem val_c₄_eq_of_isMinimal (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (M : WeierstrassCurve K) (D : VariableChange K) [IsMinimal R M] [IsMinimal R (D • M)]
    (hΔ : M.Δ ≠ 0) :
    valuation K (maximalIdeal R) (D • M).c₄ = valuation K (maximalIdeal R) M.c₄ := by
  rw [variableChange_c₄, map_mul, map_pow, val_u_eq_one_of_isMinimal R M D hΔ, one_pow, one_mul]

theorem hasGoodReduction_iff_of_isMinimal (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (M : WeierstrassCurve K) (D : VariableChange K) [IsMinimal R M] [IsMinimal R (D • M)] :
    HasGoodReduction R (D • M) ↔ HasGoodReduction R M := by
  simp only [hasGoodReduction_iff, val_Δ_eq_of_isMinimal R M D]
  constructor <;> rintro ⟨_, h⟩ <;> exact ⟨inferInstance, h⟩

theorem hasMultiplicativeReduction_iff_of_isMinimal (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (M : WeierstrassCurve K) (D : VariableChange K) [IsMinimal R M] [IsMinimal R (D • M)]
    (hΔ : M.Δ ≠ 0) :
    HasMultiplicativeReduction R (D • M) ↔ HasMultiplicativeReduction R M := by
  simp only [hasMultiplicativeReduction_iff, val_Δ_eq_of_isMinimal R M D,
    val_c₄_eq_of_isMinimal R M D hΔ]
  constructor <;> rintro ⟨_, h, h'⟩ <;> exact ⟨inferInstance, h, h'⟩

#print axioms hasMultiplicativeReduction_iff_of_isMinimal
#print axioms hasGoodReduction_iff_of_isMinimal

