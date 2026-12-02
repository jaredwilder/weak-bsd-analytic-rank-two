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

theorem minimal_variableChange_eq (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] (A : WeierstrassCurve K)
    (C : VariableChange K) :
    minimal R (C • A) = (((C • A).exists_isMinimal R).choose * C * (A.exists_isMinimal R).choose⁻¹) •
      minimal R A := by
  simp only [minimal, mul_smul, inv_smul_smul]

/-- the local Euler factor is invariant under a variable change, away from multiplicative reduction,
given the good-reduction point counts agree. -/
theorem localPolynomial_variableChange (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] (A : WeierstrassCurve K)
    (C : VariableChange K) (hΔ : A.Δ ≠ 0)
    (hnm : ¬ HasMultiplicativeReduction R (minimal R A))
    (hcard : HasGoodReduction R (minimal R A) →
      Nat.card (reduction R (minimal R (C • A))).toAffine.Point =
        Nat.card (reduction R (minimal R A)).toAffine.Point) :
    localPolynomial R (C • A) = localPolynomial R A := by
  set D := ((C • A).exists_isMinimal R).choose * C * (A.exists_isMinimal R).choose⁻¹
  have hD : minimal R (C • A) = D • minimal R A := minimal_variableChange_eq R A C
  haveI : IsMinimal R (D • minimal R A) := hD ▸ inferInstance
  have hΔm : (minimal R A).Δ ≠ 0 := by
    simp only [minimal, variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) hΔ
  have g := hasGoodReduction_iff_of_isMinimal R (minimal R A) D
  have mlt := hasMultiplicativeReduction_iff_of_isMinimal R (minimal R A) D hΔm
  unfold localPolynomial
  by_cases hg : HasGoodReduction R (minimal R A)
  · have hg' : HasGoodReduction R (minimal R (C • A)) := by rw [hD]; exact g.2 hg
    rw [if_pos hg, if_pos hg', hcard hg]
  · have hg' : ¬ HasGoodReduction R (minimal R (C • A)) := by rw [hD]; exact fun h => hg (g.1 h)
    have hm' : ¬ HasMultiplicativeReduction R (minimal R (C • A)) := by
      rw [hD]; exact fun h => hnm (mlt.1 h)
    rw [if_neg hg, if_neg hg', if_neg (fun h => hm' h.toHasMultiplicativeReduction), if_neg hm',
      if_neg (fun h => hnm h.toHasMultiplicativeReduction), if_neg hnm]

#print axioms localPolynomial_variableChange


