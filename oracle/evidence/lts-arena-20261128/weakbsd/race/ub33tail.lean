

/-! /solve#5: EVERY model of y^2 = x^3 + 4x (32a1) over Q satisfies weak BSD. -/
section Em4class
open WeierstrassCurve IsDedekindDomain IsDiscreteValuationRing

theorem Em4class_card_eq (C : VariableChange ℚ) (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (hodd : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal) :
    Nat.card ((minimal (v.adicCompletionIntegers ℚ)
        ((C.baseChange (v.adicCompletion ℚ)) • Em4Q.baseChange (v.adicCompletion ℚ))).reduction
          (v.adicCompletionIntegers ℚ)).toAffine.Point =
      Nat.card ((minimal (v.adicCompletionIntegers ℚ) (Em4Q.baseChange (v.adicCompletion ℚ))).reduction
          (v.adicCompletionIntegers ℚ)).toAffine.Point := by
  have hgood := Em4_good_at_odd v hodd
  have h12 := not_mem_pow_two v hodd 12
  let R := v.adicCompletionIntegers ℚ
  let K := v.adicCompletion ℚ
  let W' : WeierstrassCurve R := ⟨0, 0, 0, 4, 0⟩
  have hEq : W'.baseChange K = Em4Q.baseChange K := by
    ext <;> simp [W', Em4Q, WeierstrassCurve.baseChange, WeierstrassCurve.map, map_ofNat]
  rw [← hEq] at hgood ⊢
  set CK := C.baseChange K
  haveI : Finite (IsLocalRing.ResidueField R) := Nat.finite_of_card_ne_zero (by
    rw [card_residueField_adicCompletionIntegers_rat]; exact (Rat.HeightOneSpectrum.primesEquiv v).2.ne_zero)
  letI : Fintype (IsLocalRing.ResidueField R) := Fintype.ofFinite _
  classical
  haveI : IsIntegral R (W'.baseChange K) := by rw [hEq]; infer_instance
  have hW : HeightOneSpectrum.valuation K (maximalIdeal R) (W'.baseChange K).Δ = 1 := by
    rw [hEq]
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, Em4Q_Δ, map_neg, map_ofNat,
      Valuation.map_neg]
    simpa using dvr_val_unit v h12
  have hv2 : HeightOneSpectrum.valuation K (maximalIdeal R) (2 : K) = 1 := by
    simpa using dvr_val_unit v hodd
  have hc1 : (W'.baseChange K).a₁ = 0 := by simp [W', WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have hc2 : (W'.baseChange K).a₂ = 0 := by simp [W', WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have hc3 : (W'.baseChange K).a₃ = 0 := by simp [W', WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have hc6 : (W'.baseChange K).a₆ = 0 := by simp [W', WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have hA : HeightOneSpectrum.valuation K (maximalIdeal R) (W'.baseChange K).a₄ ≤ 1 := by
    have : (W'.baseChange K).a₄ = algebraMap R K 4 := by
      simp [W', WeierstrassCurve.baseChange, WeierstrassCurve.map]
    rw [this]; exact HeightOneSpectrum.valuation_le_one _ _
  have hΔW' : W'.Δ = -4096 := by
    simp [W', WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈]; norm_num
  haveI : (W'.map (IsLocalRing.residue R)).IsElliptic := by
    refine ((W'.map (IsLocalRing.residue R)).isElliptic_iff).2 (Ne.isUnit ?_)
    rw [WeierstrassCurve.map_Δ, hΔW', Ne, IsLocalRing.residue_eq_zero_iff]
    intro hm
    have hlt : HeightOneSpectrum.valuation K (maximalIdeal R) (algebraMap R K (-4096)) < 1 :=
      (valuation_lt_one_iff_mem _ _).2 hm
    have : HeightOneSpectrum.valuation K (maximalIdeal R) (algebraMap R K (-4096)) = 1 := by
      have := hW
      simpa [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, hΔW'] using this
    rw [this] at hlt
    exact lt_irrefl _ hlt
  haveI : (((W'.baseChange K).minimal R).reduction R).IsElliptic :=
    (hasGoodReduction_iff_isElliptic_reduction R).1 hgood
  have J := card_point_minimal_reduction_A R W' hc1 hc2 hc3 hc6 hA hW hv2
  set A := W'.baseChange K
  set D := ((CK • A).exists_isMinimal R).choose * CK * (A.exists_isMinimal R).choose⁻¹
  have hD : minimal R (CK • A) = D • minimal R A := minimal_variableChange_eq R A CK
  haveI : IsMinimal R (D • minimal R A) := hD ▸ inferInstance
  have goodC : HasGoodReduction R (minimal R (CK • A)) := by
    rw [hD]; exact (hasGoodReduction_iff_of_isMinimal R (minimal R A) D).2 hgood
  set ch := ((CK • A).exists_isMinimal R).choose
  have e : (ch * CK) • A = minimal R (CK • A) := by rw [mul_smul]; rfl
  haveI : IsMinimal R ((ch * CK) • A) := e ▸ inferInstance
  haveI : IsIntegral R ((ch * CK) • A) := inferInstance
  have good' : HasGoodReduction R ((ch * CK) • A) := e ▸ goodC
  haveI : (((ch * CK) • A).reduction R).IsElliptic :=
    (hasGoodReduction_iff_isElliptic_reduction R).1 good'
  have key := card_point_reduction_minimal_eq_A R W' (ch * CK) hc1 hc2 hc3 hc6 hA hW
    good'.goodReduction hv2
  rw [card_red_congr R e.symm, key, ← J]

theorem Em4class_LFunction (C : VariableChange ℚ) : (C • Em4Q).LFunction = Em4Q.LFunction := by
  unfold WeierstrassCurve.LFunction
  congr 1
  funext p
  unfold localEulerFactor localPowerSeries
  rw [varChange_baseChange]
  have hΔ : (Em4Q.baseChange (p.adicCompletion ℚ)).Δ ≠ 0 := by
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, Em4Q_Δ]
    exact (map_ne_zero _).2 (by norm_num)
  have hnm : ¬ HasMultiplicativeReduction (p.adicCompletionIntegers ℚ)
      (minimal (p.adicCompletionIntegers ℚ) (Em4Q.baseChange (p.adicCompletion ℚ))) := by
    by_cases h2 : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ∈ p.asIdeal
    · exact Em4_not_mult_at_two p (two_place p h2)
    · exact (Em4_good_at_odd p h2).not_hasMultiplicativeReduction
  rw [localPolynomial_variableChange _ _ _ hΔ hnm (fun hg => by
    by_cases h2 : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ∈ p.asIdeal
    · exact absurd hg (Em4_not_good_at_two p (two_place p h2))
    · exact Em4class_card_eq C p h2)]

/-- **WEAK BSD FOR EVERY MODEL OF y² = x³ + 4x OVER ℚ.** -/
theorem Em4class_weakBSD (C : VariableChange ℚ) :
    WeierstrassCurve.Affine.NumberField.WeakBSD (C • Em4Q).toAffine := by
  apply weakBSD_E32_of_coeff
  · show (⟨0, 0, 0, -1, 0⟩ : WeierstrassCurve ℚ).LFunction = (C • Em4Q).LFunction
    rw [Em4class_LFunction]; exact Em4_LFunction.symm
  · rw [E32R.rank_zero]
    have h := finrank_point_variableChange Em4Q C
    rw [h]; exact Em4R.rank_zero.symm

theorem weakBSD_of_iso_Em4 (E : WeierstrassCurve ℚ) (h : ∃ C : VariableChange ℚ, E = C • Em4Q) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E.toAffine := by
  obtain ⟨C, rfl⟩ := h
  exact Em4class_weakBSD C

end Em4class

#print axioms weakBSD_of_iso_Em4
