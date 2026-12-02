

/-! /solve#5: EVERY model of y^2 = x^3 + 1 (36a1) over Q satisfies weak BSD. Stands on the peer's
C36_weakBSD (c36_standalone.lean) + our point-group iso and minimal-model invariance. -/
section C36class
open WeierstrassCurve IsDedekindDomain IsDiscreteValuationRing

theorem varChange_baseChange' (C : VariableChange ℚ) (W : WeierstrassCurve ℚ) (K : Type*) [Field K]
    [Algebra ℚ K] : (C • W).baseChange K = (C.baseChange K) • W.baseChange K := by
  simp [WeierstrassCurve.baseChange, VariableChange.baseChange, WeierstrassCurve.map_variableChange]

theorem card_red_congr' (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] {X Y : WeierstrassCurve K}
    [IsMinimal R X] [IsMinimal R Y] (h : X = Y) :
    Nat.card (X.reduction R).toAffine.Point = Nat.card (Y.reduction R).toAffine.Point := by
  subst h; rfl

theorem place_of_dvd (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ)) (q : ℕ) (hq : q.Prime)
    (h : ((q : ℤ) : NumberField.RingOfIntegers ℚ) ∈ v.asIdeal) :
    v.asIdeal = Ideal.span {((q : ℤ) : NumberField.RingOfIntegers ℚ)} := by
  have hd := (int_mem_place_iff v q).1 h
  have hp := (Rat.HeightOneSpectrum.primesEquiv v).2
  have h2 : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = q :=
    (Nat.prime_dvd_prime_iff_eq hp hq).1 (by exact_mod_cast hd)
  rw [place_asIdeal_eq v, h2]

theorem mem_432 (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (h : ((432 : ℤ) : NumberField.RingOfIntegers ℚ) ∈ v.asIdeal) :
    ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ∈ v.asIdeal ∨ ((3 : ℤ) : NumberField.RingOfIntegers ℚ) ∈ v.asIdeal := by
  have e : ((432 : ℤ) : NumberField.RingOfIntegers ℚ) =
      ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ^ 4 * ((3 : ℤ) : NumberField.RingOfIntegers ℚ) ^ 3 := by
    push_cast; norm_num
  rw [e] at h
  rcases v.isPrime.mem_or_mem h with h2 | h3
  · exact Or.inl (v.isPrime.mem_of_pow_mem 4 h2)
  · exact Or.inr (v.isPrime.mem_of_pow_mem 3 h3)

theorem C36class_card_eq (C : VariableChange ℚ) (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (h432 : ((432 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal) :
    Nat.card ((minimal (v.adicCompletionIntegers ℚ)
        ((C.baseChange (v.adicCompletion ℚ)) • C36Q.baseChange (v.adicCompletion ℚ))).reduction
          (v.adicCompletionIntegers ℚ)).toAffine.Point =
      Nat.card ((minimal (v.adicCompletionIntegers ℚ) (C36Q.baseChange (v.adicCompletion ℚ))).reduction
          (v.adicCompletionIntegers ℚ)).toAffine.Point := by
  have hgood := C36_good_away_from_6 v h432
  have h2n : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal := fun h => h432 (by
    have : ((432 : ℤ) : NumberField.RingOfIntegers ℚ) = 216 * ((2 : ℤ) : NumberField.RingOfIntegers ℚ) := by
      push_cast; norm_num
    rw [this]; exact v.asIdeal.mul_mem_left _ h)
  have h3n : ((3 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal := fun h => h432 (by
    have : ((432 : ℤ) : NumberField.RingOfIntegers ℚ) = 144 * ((3 : ℤ) : NumberField.RingOfIntegers ℚ) := by
      push_cast; norm_num
    rw [this]; exact v.asIdeal.mul_mem_left _ h)
  let R := v.adicCompletionIntegers ℚ
  let K := v.adicCompletion ℚ
  let W' : WeierstrassCurve R := ⟨0, 0, 0, 0, 1⟩
  have hEq : W'.baseChange K = C36Q.baseChange K := by
    ext <;> simp [W', C36Q, WeierstrassCurve.baseChange, WeierstrassCurve.map]
  rw [← hEq] at hgood ⊢
  set CK := C.baseChange K
  haveI : Finite (IsLocalRing.ResidueField R) := Nat.finite_of_card_ne_zero (by
    rw [card_residueField_adicCompletionIntegers_rat]; exact (Rat.HeightOneSpectrum.primesEquiv v).2.ne_zero)
  letI : Fintype (IsLocalRing.ResidueField R) := Fintype.ofFinite _
  classical
  haveI : IsIntegral R (W'.baseChange K) := by rw [hEq]; infer_instance
  have hm432 : ((-432 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal := by
    intro h; apply h432; have := v.asIdeal.neg_mem h; push_cast at this ⊢; simpa using this
  have hW : HeightOneSpectrum.valuation K (maximalIdeal R) (W'.baseChange K).Δ = 1 := by
    rw [hEq]
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, C36Q_Δ]
    simpa using dvr_val_unit v hm432
  have hv2 : HeightOneSpectrum.valuation K (maximalIdeal R) (2 : K) = 1 := by
    simpa using dvr_val_unit v h2n
  have hv3 : HeightOneSpectrum.valuation K (maximalIdeal R) (3 : K) = 1 := by
    simpa using dvr_val_unit v h3n
  have hΔW' : W'.Δ = -432 := by
    simp [W', WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈]; norm_num
  haveI : (W'.map (IsLocalRing.residue R)).IsElliptic := by
    refine ((W'.map (IsLocalRing.residue R)).isElliptic_iff).2 (Ne.isUnit ?_)
    rw [WeierstrassCurve.map_Δ, hΔW', Ne, IsLocalRing.residue_eq_zero_iff]
    intro hm
    have hlt : HeightOneSpectrum.valuation K (maximalIdeal R) (algebraMap R K (-432)) < 1 :=
      (valuation_lt_one_iff_mem _ _).2 hm
    have : HeightOneSpectrum.valuation K (maximalIdeal R) (algebraMap R K (-432)) = 1 := by
      have := hW
      simpa [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, hΔW'] using this
    rw [this] at hlt
    exact lt_irrefl _ hlt
  haveI : (((W'.baseChange K).minimal R).reduction R).IsElliptic :=
    (hasGoodReduction_iff_isElliptic_reduction R).1 hgood
  have J := card_point_minimal_reduction R W' hW hv2 hv3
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
  have key := card_point_reduction_minimal_eq R W' (ch * CK) hW good'.goodReduction hv2 hv3
  rw [card_red_congr' R e.symm, key, ← J]

theorem C36class_LFunction (C : VariableChange ℚ) : (C • C36Q).LFunction = C36Q.LFunction := by
  unfold WeierstrassCurve.LFunction
  congr 1
  funext p
  unfold localEulerFactor localPowerSeries
  rw [varChange_baseChange']
  have hΔ : (C36Q.baseChange (p.adicCompletion ℚ)).Δ ≠ 0 := by
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, C36Q_Δ]
    exact (map_ne_zero _).2 (by norm_num)
  have hnm := not_mult_minimal_c4 (p.adicCompletionIntegers ℚ) _ (C36_c4_bc p)
  rw [localPolynomial_variableChange _ _ _ hΔ hnm (fun hg => by
    by_cases h432 : ((432 : ℤ) : NumberField.RingOfIntegers ℚ) ∈ p.asIdeal
    · exfalso
      rcases mem_432 p h432 with h2 | h3
      · exact not_good_minimal_gen _ _ 4 (by norm_num)
          (C36_Δval_two p (place_of_dvd p 2 Nat.prime_two (by exact_mod_cast h2))) hg
      · exact not_good_minimal_gen _ _ 3 (by norm_num)
          (C36_Δval_three p (place_of_dvd p 3 Nat.prime_three (by exact_mod_cast h3))) hg
    · exact C36class_card_eq C p h432)]

/-- **WEAK BSD FOR EVERY MODEL OF y² = x³ + 1 OVER ℚ.** -/
theorem C36class_weakBSD (C : VariableChange ℚ) :
    WeierstrassCurve.Affine.NumberField.WeakBSD (C • C36Q).toAffine := by
  obtain ⟨L, ⟨hm, hs⟩, ho⟩ := C36_weakBSD
  refine ⟨L, ⟨hm, fun s hs' => (hs s hs').trans ?_⟩, ?_⟩
  · show LSeries _ s = LSeries _ s
    congr 2
    exact congrArg DFunLike.coe (C36class_LFunction C).symm
  · rw [ho]
    exact_mod_cast (finrank_point_variableChange C36Q C).symm

theorem weakBSD_of_iso_C36 (E : WeierstrassCurve ℚ) (h : ∃ C : VariableChange ℚ, E = C • C36Q) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E.toAffine := by
  obtain ⟨C, rfl⟩ := h
  exact C36class_weakBSD C

end C36class

#print axioms weakBSD_of_iso_C36
