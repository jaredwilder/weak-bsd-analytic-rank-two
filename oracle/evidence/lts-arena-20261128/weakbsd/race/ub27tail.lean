

/-! /solve#5 TAKE IT: EVERY Weierstrass model of y^2 = x^3 - x over Q (every C • E32, C any variable
change over Q - infinitely many curves, incl. y^2 = x^3 - u^4 x) satisfies weak BSD. -/
section E32class
open WeierstrassCurve IsDedekindDomain IsDiscreteValuationRing

theorem varChange_baseChange (C : VariableChange ℚ) (W : WeierstrassCurve ℚ) (K : Type*) [Field K]
    [Algebra ℚ K] : (C • W).baseChange K = (C.baseChange K) • W.baseChange K := by
  simp [WeierstrassCurve.baseChange, VariableChange.baseChange, WeierstrassCurve.map_variableChange]

theorem E32class_card_eq (C : VariableChange ℚ) (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (hodd : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal) :
    Nat.card ((minimal (v.adicCompletionIntegers ℚ)
        ((C.baseChange (v.adicCompletion ℚ)) • E32Q.baseChange (v.adicCompletion ℚ))).reduction
          (v.adicCompletionIntegers ℚ)).toAffine.Point =
      Nat.card ((minimal (v.adicCompletionIntegers ℚ) (E32Q.baseChange (v.adicCompletion ℚ))).reduction
          (v.adicCompletionIntegers ℚ)).toAffine.Point := by
  have hgood := E32_good_at_odd v hodd
  have h64 : ((64 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal := by
    intro h
    apply hodd
    have : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ^ 6 ∈ v.asIdeal := by
      push_cast at h ⊢; norm_num at h ⊢; exact h
    exact v.isPrime.mem_of_pow_mem 6 this
  let R := v.adicCompletionIntegers ℚ
  let K := v.adicCompletion ℚ
  let W' : WeierstrassCurve R := ⟨0, 0, 0, -1, 0⟩
  have hEq : W'.baseChange K = E32Q.baseChange K := by
    ext <;> simp [W', E32Q, WeierstrassCurve.baseChange, WeierstrassCurve.map]
  rw [← hEq] at hgood ⊢
  set CK := C.baseChange K
  haveI : Finite (IsLocalRing.ResidueField R) := Nat.finite_of_card_ne_zero (by
    rw [card_residueField_adicCompletionIntegers_rat]; exact (Rat.HeightOneSpectrum.primesEquiv v).2.ne_zero)
  letI : Fintype (IsLocalRing.ResidueField R) := Fintype.ofFinite _
  classical
  haveI : IsIntegral R (W'.baseChange K) := by rw [hEq]; infer_instance
  have hW : HeightOneSpectrum.valuation K (maximalIdeal R) (W'.baseChange K).Δ = 1 := by
    rw [hEq]
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, E32Q_Δ, map_ofNat]
    simpa using dvr_val_unit v h64
  have hv2 : HeightOneSpectrum.valuation K (maximalIdeal R) (2 : K) = 1 := by
    simpa using dvr_val_unit v hodd
  have hc1 : (W'.baseChange K).a₁ = 0 := by simp [W', WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have hc2 : (W'.baseChange K).a₂ = 0 := by simp [W', WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have hc3 : (W'.baseChange K).a₃ = 0 := by simp [W', WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have hc4 : (W'.baseChange K).a₄ = -1 := by simp [W', WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have hc6 : (W'.baseChange K).a₆ = 0 := by simp [W', WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have hΔW' : W'.Δ = 64 := by
    simp [W', WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈]; norm_num
  haveI : (W'.map (IsLocalRing.residue R)).IsElliptic := by
    refine ((W'.map (IsLocalRing.residue R)).isElliptic_iff).2 (Ne.isUnit ?_)
    rw [WeierstrassCurve.map_Δ, hΔW', Ne, IsLocalRing.residue_eq_zero_iff]
    intro hm
    have hlt : HeightOneSpectrum.valuation K (maximalIdeal R) (algebraMap R K 64) < 1 :=
      (valuation_lt_one_iff_mem _ _).2 hm
    have : HeightOneSpectrum.valuation K (maximalIdeal R) (algebraMap R K 64) = 1 := by
      have := hW
      simpa [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, hΔW'] using this
    rw [this] at hlt
    exact lt_irrefl _ hlt
  haveI : (((W'.baseChange K).minimal R).reduction R).IsElliptic :=
    (hasGoodReduction_iff_isElliptic_reduction R).1 hgood
  have J := card_point_minimal_reduction_E32 R W' hc1 hc2 hc3 hc4 hc6 hW hv2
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
  have key := card_point_reduction_minimal_eq_E32 R W' (ch * CK) hc1 hc2 hc3 hc4 hc6 hW
    good'.goodReduction hv2
  rw [card_red_congr R e.symm, key, ← J]

theorem E32class_LFunction (C : VariableChange ℚ) : (C • E32Q).LFunction = E32Q.LFunction := by
  unfold WeierstrassCurve.LFunction
  congr 1
  funext p
  unfold localEulerFactor localPowerSeries
  rw [varChange_baseChange]
  have hΔ : (E32Q.baseChange (p.adicCompletion ℚ)).Δ ≠ 0 := by
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, E32Q_Δ]
    exact (map_ne_zero _).2 (by norm_num)
  have hnm : ¬ HasMultiplicativeReduction (p.adicCompletionIntegers ℚ)
      (minimal (p.adicCompletionIntegers ℚ) (E32Q.baseChange (p.adicCompletion ℚ))) := by
    by_cases h2 : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ∈ p.asIdeal
    · exact E32_not_mult_at_two p (two_place p h2)
    · exact (E32_good_at_odd p h2).not_hasMultiplicativeReduction
  rw [localPolynomial_variableChange _ _ _ hΔ hnm (fun hg => by
    by_cases h2 : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ∈ p.asIdeal
    · exact absurd hg (E32_not_good_at_two p (two_place p h2))
    · exact E32class_card_eq C p h2)]

/-- **WEAK BSD FOR EVERY MODEL OF y² = x³ − x OVER ℚ**: for every variable change C over ℚ,
the curve C • E32 satisfies weak BSD, unconditionally. -/
theorem E32class_weakBSD (C : VariableChange ℚ) :
    WeierstrassCurve.Affine.NumberField.WeakBSD (C • E32Q).toAffine := by
  apply weakBSD_E32_of_coeff
  · show (⟨0, 0, 0, -1, 0⟩ : WeierstrassCurve ℚ).LFunction = (C • E32Q).LFunction
    exact (E32class_LFunction C).symm
  · exact (finrank_point_variableChange E32Q C).symm

/-- any curve over Q isomorphic (over Q) to y² = x³ − x satisfies weak BSD. -/
theorem weakBSD_of_iso_E32 (E : WeierstrassCurve ℚ) (h : ∃ C : VariableChange ℚ, E = C • E32Q) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E.toAffine := by
  obtain ⟨C, rfl⟩ := h
  exact E32class_weakBSD C

end E32class

#print axioms weakBSD_of_iso_E32
