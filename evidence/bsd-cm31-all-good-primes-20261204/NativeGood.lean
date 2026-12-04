import GlobalResidue
/-! Native chosen-minimal Euler denominator from a good integral equation. -/
namespace BSDLift
open WeierstrassCurve IsDedekindDomain IsDiscreteValuationRing Polynomial
noncomputable section
set_option maxHeartbeats 6000000
section DVR
variable (R:Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {L:Type*} [Field L] [Algebra R L] [IsFractionRing R L]
variable [Fintype (IsLocalRing.ResidueField R)] [DecidableEq (IsLocalRing.ResidueField R)]

theorem val_unit_of_residue (x:R) (hx:IsLocalRing.residue R x≠0) :
    (HeightOneSpectrum.valuation L (maximalIdeal R)) (algebraMap R L x)=1 :=
  (HeightOneSpectrum.valuation_eq_one_iff_notMem (K:=L) (maximalIdeal R)).mpr
    (fun h=>hx ((IsLocalRing.residue_eq_zero_iff x).mpr h))

theorem native_good_poly (W:WeierstrassCurve R)
    (hd:(W.map (IsLocalRing.residue R)).Δ≠0)
    (h2:IsLocalRing.residue R (2:R)≠0)
    (h3:IsLocalRing.residue R (3:R)≠0) :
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
  have hcount:=bsdCJ_card_point_minimal_reduction R W hv
    (by simpa only [map_ofNat] using val_unit_of_residue (L:=L) R (2:R) h2)
    (by simpa only [map_ofNat] using val_unit_of_residue (L:=L) R (3:R) h3)
  change V.localPolynomial R=_
  unfold WeierstrassCurve.localPolynomial
  rw [if_pos hmin,hcount]

#print axioms native_good_poly
end DVR
end
end BSDLift
