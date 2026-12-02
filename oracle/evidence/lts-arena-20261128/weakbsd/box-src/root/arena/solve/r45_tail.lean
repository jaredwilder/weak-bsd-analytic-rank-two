
/- /solve#2 step 15: THE GAP (minimal-model count bridge at p = 3 for E_5) - chain cloned for EVERY
y² = x³ + a₄x (a₄ integral automatically from IsIntegral), then E5_red_count at every p ∤ 10. -/
section JoinA4
open IsDiscreteValuationRing IsDedekindDomain WeierstrassCurve

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

theorem exists_integral_variableChange_A4 (W : WeierstrassCurve K) [IsIntegral R W] (C : VariableChange K)
    [IsIntegral R (C • W)] (ha1 : W.a₁ = 0) (ha2 : W.a₂ = 0) (ha3 : W.a₃ = 0) (ha6 : W.a₆ = 0)
    (hW : HeightOneSpectrum.valuation K (maximalIdeal R) W.Δ = 1)
    (hCW : HeightOneSpectrum.valuation K (maximalIdeal R) (C • W).Δ = 1)
    (h2 : HeightOneSpectrum.valuation K (maximalIdeal R) (2 : K) = 1) :
    ∃ C' : VariableChange R, C'.map (algebraMap R K) = C := by
  have hu := valuation_u_eq_one_of_both_unit_disc R W C hW hCW
  have ha4 : HeightOneSpectrum.valuation K (maximalIdeal R) W.a₄ ≤ 1 := by
    rw [← integralModel_a₄_eq R W]; exact HeightOneSpectrum.valuation_le_one _ _
  obtain ⟨u', hu'⟩ := exists_unit_lift_of_valuation_eq_one R (C.u : K) hu
  obtain ⟨r', hr'⟩ := exists_lift_of_valuation_le_one R C.r
    (valuation_r_le_one_a4 R W C ha1 ha2 ha3 ha4 ha6 hu h2)
  obtain ⟨s', hs'⟩ := exists_lift_of_valuation_le_one R C.s (valuation_s_le_one R W C hu h2)
  obtain ⟨t', ht'⟩ := exists_lift_of_valuation_le_one R C.t (valuation_t_le_one_E32 R W C ha1 ha3 hu h2)
  refine ⟨⟨u', r', s', t'⟩, ?_⟩
  ext
  · simp [VariableChange.map, hu']
  · simp [VariableChange.map, hr']
  · simp [VariableChange.map, hs']
  · simp [VariableChange.map, ht']

theorem card_reduction_minimal_eq_A4 (W' : WeierstrassCurve R) [IsIntegral R (W'⁄K)]
    (C : VariableChange K) [IsIntegral R (C • (W'⁄K))] [IsMinimal R (C • (W'⁄K))]
    (ha1 : (W'⁄K).a₁ = 0) (ha2 : (W'⁄K).a₂ = 0) (ha3 : (W'⁄K).a₃ = 0) (ha6 : (W'⁄K).a₆ = 0)
    (hW : HeightOneSpectrum.valuation K (maximalIdeal R) (W'⁄K).Δ = 1)
    (hCW : HeightOneSpectrum.valuation K (maximalIdeal R) (C • (W'⁄K)).Δ = 1)
    (h2 : HeightOneSpectrum.valuation K (maximalIdeal R) (2 : K) = 1) :
    Nat.card {xy : IsLocalRing.ResidueField R × IsLocalRing.ResidueField R //
        ((C • (W'⁄K)).reduction R).toAffine.Equation xy.1 xy.2} =
      Nat.card {xy : IsLocalRing.ResidueField R × IsLocalRing.ResidueField R //
        (W'.map (IsLocalRing.residue R)).toAffine.Equation xy.1 xy.2} := by
  obtain ⟨C', rfl⟩ := exists_integral_variableChange_A4 R (W'⁄K) C ha1 ha2 ha3 ha6 hW hCW h2
  rw [reduction_variableChange_eq R W' C']
  exact card_solutions_variableChange _ _

theorem card_point_reduction_minimal_eq_A4 (W' : WeierstrassCurve R) [IsIntegral R (W'⁄K)]
    (C : VariableChange K) [IsIntegral R (C • (W'⁄K))] [IsMinimal R (C • (W'⁄K))]
    [Fintype (IsLocalRing.ResidueField R)] [DecidableEq (IsLocalRing.ResidueField R)]
    [((C • (W'⁄K)).reduction R).IsElliptic] [(W'.map (IsLocalRing.residue R)).IsElliptic]
    (ha1 : (W'⁄K).a₁ = 0) (ha2 : (W'⁄K).a₂ = 0) (ha3 : (W'⁄K).a₃ = 0) (ha6 : (W'⁄K).a₆ = 0)
    (hW : HeightOneSpectrum.valuation K (maximalIdeal R) (W'⁄K).Δ = 1)
    (hCW : HeightOneSpectrum.valuation K (maximalIdeal R) (C • (W'⁄K)).Δ = 1)
    (h2 : HeightOneSpectrum.valuation K (maximalIdeal R) (2 : K) = 1) :
    Nat.card ((C • (W'⁄K)).reduction R).toAffine.Point =
      Nat.card (W'.map (IsLocalRing.residue R)).toAffine.Point := by
  rw [WeierstrassCurve.Affine.card_point_eq_card_equation_add_one,
    WeierstrassCurve.Affine.card_point_eq_card_equation_add_one,
    card_reduction_minimal_eq_A4 R W' C ha1 ha2 ha3 ha6 hW hCW h2]

theorem card_point_minimal_reduction_A4 (W' : WeierstrassCurve R) [IsIntegral R (W'⁄K)]
    [IsIntegral R ((W'⁄K).minimal R)]
    [Fintype (IsLocalRing.ResidueField R)] [DecidableEq (IsLocalRing.ResidueField R)]
    [(((W'⁄K).minimal R).reduction R).IsElliptic] [(W'.map (IsLocalRing.residue R)).IsElliptic]
    (ha1 : (W'⁄K).a₁ = 0) (ha2 : (W'⁄K).a₂ = 0) (ha3 : (W'⁄K).a₃ = 0) (ha6 : (W'⁄K).a₆ = 0)
    (hW : HeightOneSpectrum.valuation K (maximalIdeal R) (W'⁄K).Δ = 1)
    (h2 : HeightOneSpectrum.valuation K (maximalIdeal R) (2 : K) = 1) :
    Nat.card (((W'⁄K).minimal R).reduction R).toAffine.Point =
      Nat.card (W'.map (IsLocalRing.residue R)).toAffine.Point := by
  haveI hI : IsIntegral R ((exists_isMinimal R (W'⁄K)).choose • (W'⁄K)) :=
    ‹IsIntegral R ((W'⁄K).minimal R)›
  haveI hM : IsMinimal R ((exists_isMinimal R (W'⁄K)).choose • (W'⁄K)) :=
    (exists_isMinimal R (W'⁄K)).choose_spec
  haveI hE : (((exists_isMinimal R (W'⁄K)).choose • (W'⁄K)).reduction R).IsElliptic :=
    ‹(((W'⁄K).minimal R).reduction R).IsElliptic›
  exact card_point_reduction_minimal_eq_A4 R W' (exists_isMinimal R (W'⁄K)).choose ha1 ha2 ha3 ha6
    hW (valuation_Δ_minimal_eq_one R (W'⁄K) hW) h2
end JoinA4

#print axioms card_point_minimal_reduction_A4
