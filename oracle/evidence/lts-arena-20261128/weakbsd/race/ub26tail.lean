

/-! /solve#5 TAKE IT: THE SECOND CURVE. y^2 = x^3 - 16x satisfies weak BSD, unconditionally. -/
section E16close
open WeierstrassCurve IsDedekindDomain IsDiscreteValuationRing

def E16Q : WeierstrassCurve ℚ := ⟨0, 0, 0, -16, 0⟩

noncomputable def C0 : VariableChange ℚ := ⟨Units.mk0 (1 / 2 : ℚ) (by norm_num), 0, 0, 0⟩

theorem E16Q_eq : E16Q = C0 • E32Q := by
  ext <;> simp [E16Q, E32Q, C0, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆] <;> norm_num

theorem E16Q_baseChange (K : Type*) [Field K] [Algebra ℚ K] :
    E16Q.baseChange K = (C0.baseChange K) • E32Q.baseChange K := by
  rw [E16Q_eq]
  simp [WeierstrassCurve.baseChange, VariableChange.baseChange, WeierstrassCurve.map_variableChange]

theorem card_red_congr (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] {X Y : WeierstrassCurve K}
    [IsMinimal R X] [IsMinimal R Y] (h : X = Y) :
    Nat.card (X.reduction R).toAffine.Point = Nat.card (Y.reduction R).toAffine.Point := by
  subst h; rfl

theorem two_place (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (h : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ∈ v.asIdeal) :
    v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)} := by
  have hd := (int_mem_place_iff v 2).1 h
  have hp := (Rat.HeightOneSpectrum.primesEquiv v).2
  have h2 : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = 2 :=
    (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (by exact_mod_cast hd)
  rw [place_asIdeal_eq v, h2]
  rfl

theorem E16_card_eq (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (hodd : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal) :
    Nat.card ((minimal (v.adicCompletionIntegers ℚ)
        ((C0.baseChange (v.adicCompletion ℚ)) • E32Q.baseChange (v.adicCompletion ℚ))).reduction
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
  set C0K := C0.baseChange K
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
  -- W'.map residue is elliptic: its Δ is the residue of 64, a unit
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
  -- E32 side
  haveI : (((W'.baseChange K).minimal R).reduction R).IsElliptic :=
    (hasGoodReduction_iff_isElliptic_reduction R).1 hgood
  have J := card_point_minimal_reduction_E32 R W' hc1 hc2 hc3 hc4 hc6 hW hv2
  -- E16 side
  set A := W'.baseChange K
  have hΔA : A.Δ ≠ 0 := by
    intro h0; rw [h0] at hW; simp at hW
  set D := ((C0K • A).exists_isMinimal R).choose * C0K * (A.exists_isMinimal R).choose⁻¹
  have hD : minimal R (C0K • A) = D • minimal R A := minimal_variableChange_eq R A C0K
  haveI : IsMinimal R (D • minimal R A) := hD ▸ inferInstance
  have good16 : HasGoodReduction R (minimal R (C0K • A)) := by
    rw [hD]; exact (hasGoodReduction_iff_of_isMinimal R (minimal R A) D).2 hgood
  set ch := ((C0K • A).exists_isMinimal R).choose
  have e : (ch * C0K) • A = minimal R (C0K • A) := by rw [mul_smul]; rfl
  haveI : IsMinimal R ((ch * C0K) • A) := e ▸ inferInstance
  haveI : IsIntegral R ((ch * C0K) • A) := inferInstance
  have good' : HasGoodReduction R ((ch * C0K) • A) := e ▸ good16
  haveI : (((ch * C0K) • A).reduction R).IsElliptic :=
    (hasGoodReduction_iff_isElliptic_reduction R).1 good'
  have key := card_point_reduction_minimal_eq_E32 R W' (ch * C0K) hc1 hc2 hc3 hc4 hc6 hW
    good'.goodReduction hv2
  rw [card_red_congr R e.symm, key, ← J]

theorem E16_LFunction : E16Q.LFunction = E32Q.LFunction := by
  unfold WeierstrassCurve.LFunction
  congr 1
  funext p
  unfold localEulerFactor localPowerSeries
  rw [E16Q_baseChange]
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
    · exact E16_card_eq p h2)]

/-- **WEAK BSD FOR y² = x³ − 16x**, unconditional: the second curve. -/
theorem E16_weakBSD : WeierstrassCurve.Affine.NumberField.WeakBSD E16Q.toAffine := by
  apply weakBSD_E32_of_coeff
  · show (⟨0, 0, 0, -1, 0⟩ : WeierstrassCurve ℚ).LFunction = E16Q.LFunction
    exact E16_LFunction.symm
  · have h := finrank_point_variableChange E32Q C0
    rw [← E16Q_eq] at h
    exact h.symm

end E16close

#print axioms E16_weakBSD
