import ShortChange
namespace BSDExcept
open BSDLift WeierstrassCurve IsDedekindDomain IsDiscreteValuationRing
noncomputable section
set_option maxHeartbeats 1500000
variable (R:Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K:Type*} [Field K] [Algebra R K] [IsFractionRing R K]
theorem card_reduction_short (W' : WeierstrassCurve R) [IsIntegral R (W'⁄K)]
    (C : VariableChange K) [IsIntegral R (C • (W'⁄K))] [IsMinimal R (C • (W'⁄K))]
    (hW : HeightOneSpectrum.valuation K (maximalIdeal R) (W'⁄K).Δ = 1)
    (hCW : HeightOneSpectrum.valuation K (maximalIdeal R) (C • (W'⁄K)).Δ = 1)
    (h2 : HeightOneSpectrum.valuation K (maximalIdeal R) (2 : K) = 1)
    (h1:W'.a₁=0) (ha2:W'.a₂=0) (h3:W'.a₃=0) (h6:W'.a₆=0) :
    Nat.card {xy : IsLocalRing.ResidueField R × IsLocalRing.ResidueField R //
        ((C • (W'⁄K)).reduction R).toAffine.Equation xy.1 xy.2} =
      Nat.card {xy : IsLocalRing.ResidueField R × IsLocalRing.ResidueField R //
        (W'.map (IsLocalRing.residue R)).toAffine.Equation xy.1 xy.2} := by
  obtain ⟨C', rfl⟩ := integral_change_short R (W'⁄K) C hW hCW h2
    (by change algebraMap R K W'.a₁=0; rw [h1,map_zero])
    (by change algebraMap R K W'.a₂=0; rw [ha2,map_zero])
    (by change algebraMap R K W'.a₃=0; rw [h3,map_zero])
    (by change algebraMap R K W'.a₆=0; rw [h6,map_zero])
  rw [bsdCJ_reduction_variableChange_eq R W' C']
  exact bsdCJ_card_solutions_variableChange _ _

/-! /winner push: the same equality at the level of the Point type the a_p bridge reads. -/
theorem card_point_reduction_short (W' : WeierstrassCurve R) [IsIntegral R (W'⁄K)]
    (C : VariableChange K) [IsIntegral R (C • (W'⁄K))] [IsMinimal R (C • (W'⁄K))]
    [Fintype (IsLocalRing.ResidueField R)] [DecidableEq (IsLocalRing.ResidueField R)]
    [((C • (W'⁄K)).reduction R).IsElliptic] [(W'.map (IsLocalRing.residue R)).IsElliptic]
    (hW : HeightOneSpectrum.valuation K (maximalIdeal R) (W'⁄K).Δ = 1)
    (hCW : HeightOneSpectrum.valuation K (maximalIdeal R) (C • (W'⁄K)).Δ = 1)
    (h2 : HeightOneSpectrum.valuation K (maximalIdeal R) (2 : K) = 1)
    (h1:W'.a₁=0) (ha2:W'.a₂=0) (h3:W'.a₃=0) (h6:W'.a₆=0) :
    Nat.card ((C • (W'⁄K)).reduction R).toAffine.Point =
      Nat.card (W'.map (IsLocalRing.residue R)).toAffine.Point := by
  rw [WeierstrassCurve.Affine.bsdCJ_card_point_eq_card_equation_add_one,
    WeierstrassCurve.Affine.bsdCJ_card_point_eq_card_equation_add_one,
    card_reduction_short R W' C hW hCW h2 h1 ha2 h3 h6]

/-! The chosen model: Mathlib's own `(W'⁄K).minimal R`, the object inside `E.LFunction`. -/
theorem card_point_minimal_short (W' : WeierstrassCurve R) [IsIntegral R (W'⁄K)]
    [IsIntegral R ((W'⁄K).minimal R)]
    [Fintype (IsLocalRing.ResidueField R)] [DecidableEq (IsLocalRing.ResidueField R)]
    [(((W'⁄K).minimal R).reduction R).IsElliptic] [(W'.map (IsLocalRing.residue R)).IsElliptic]
    (hW : HeightOneSpectrum.valuation K (maximalIdeal R) (W'⁄K).Δ = 1)
    (h2 : HeightOneSpectrum.valuation K (maximalIdeal R) (2 : K) = 1)
    (h1:W'.a₁=0) (ha2:W'.a₂=0) (h3:W'.a₃=0) (h6:W'.a₆=0) :
    Nat.card (((W'⁄K).minimal R).reduction R).toAffine.Point =
      Nat.card (W'.map (IsLocalRing.residue R)).toAffine.Point := by
  haveI hI : IsIntegral R ((exists_isMinimal R (W'⁄K)).choose • (W'⁄K)) :=
    ‹IsIntegral R ((W'⁄K).minimal R)›
  haveI hM : IsMinimal R ((exists_isMinimal R (W'⁄K)).choose • (W'⁄K)) :=
    (exists_isMinimal R (W'⁄K)).choose_spec
  haveI hE : (((exists_isMinimal R (W'⁄K)).choose • (W'⁄K)).reduction R).IsElliptic :=
    ‹(((W'⁄K).minimal R).reduction R).IsElliptic›
  exact card_point_reduction_short R W' (exists_isMinimal R (W'⁄K)).choose hW
    (bsdCJ_valuation_Δ_minimal_eq_one R (W'⁄K) hW) h2 h1 ha2 h3 h6

#print axioms card_point_minimal_short
end
end BSDExcept
