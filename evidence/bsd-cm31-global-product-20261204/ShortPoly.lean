import ShortCount
namespace BSDExcept
open BSDLift WeierstrassCurve IsDedekindDomain IsDiscreteValuationRing Polynomial
noncomputable section
set_option maxHeartbeats 1500000
variable (R:Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {L:Type*} [Field L] [Algebra R L] [IsFractionRing R L]
variable [Fintype (IsLocalRing.ResidueField R)] [DecidableEq (IsLocalRing.ResidueField R)]
theorem short_good_poly (W:WeierstrassCurve R)
    (hd:(W.map (IsLocalRing.residue R)).Δ≠0)
    (h2:IsLocalRing.residue R (2:R)≠0)
    (h1:W.a₁=0) (ha2:W.a₂=0) (h3:W.a₃=0) (h6:W.a₆=0) :
    let q:ℤ := Nat.card (IsLocalRing.ResidueField R)
    let t:ℤ := q+1-Nat.card (W.map (IsLocalRing.residue R)).toAffine.Point
    (W.baseChange L).localPolynomial R=1-C t*X+C q*X^2 := by
  dsimp
  let V:=W.baseChange L
  letI : V.IsIntegral R := ⟨⟨W,rfl⟩⟩
  have hv : (HeightOneSpectrum.valuation L (maximalIdeal R)) V.Δ=1 := by
    change (HeightOneSpectrum.valuation L (maximalIdeal R)) (W.map (algebraMap R L)).Δ=1
    rw [map_Δ]
    exact val_unit_of_residue R _ (by rwa [map_Δ] at hd)
  letI : V.HasGoodReduction R := bsdCJ_hasGoodReduction_of_valuation_Δ_eq_one R V hv
  have hmin : (V.minimal R).HasGoodReduction R :=
    GPT6CM31TrueMaximalOrderBridge.true_good_reduction_of_mathlib_chosen_minimal_model V
  letI : ((V.minimal R).reduction R).IsElliptic :=
    (hasGoodReduction_iff_isElliptic_reduction R).mp hmin
  letI : (W.map (IsLocalRing.residue R)).IsElliptic := ⟨isUnit_iff_ne_zero.mpr hd⟩
  have hcount:=card_point_minimal_short R W hv
    (by simpa only [map_ofNat] using val_unit_of_residue (L:=L) R (2:R) h2)
    h1 ha2 h3 h6
  change V.localPolynomial R=_
  unfold WeierstrassCurve.localPolynomial
  rw [if_pos hmin,hcount]


#print axioms short_good_poly
end
end BSDExcept
