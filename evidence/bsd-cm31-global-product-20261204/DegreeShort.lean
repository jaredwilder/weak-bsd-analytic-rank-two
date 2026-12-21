import ShortPoly
namespace BSDExcept
open BSDLift WeierstrassCurve IsDedekindDomain Polynomial NumberField
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
theorem degreeOne_short {K:Type*} [Field K] [NumberField K]
    (v:HeightOneSpectrum (RingOfIntegers K)) (p n:ℕ) (hp:p.Prime)
    (hlarge:2<p) (hgood:¬p∣n)
    (e:ZMod p ≃+* IsLocalRing.ResidueField (BSDLift.Rv v)) :
    (((cmInt n).map (Int.castRingHom K)).baseChange (BSDLift.Fv v)).localPolynomial (BSDLift.Rv v) =
      1-C (traceInt p n)*X+C (p:ℤ)*X^2 := by
  classical
  let R:=BSDLift.Rv v
  let L:=BSDLift.Fv v
  letI : Fact p.Prime := ⟨hp⟩
  letI : Fintype (IsLocalRing.ResidueField R) := Fintype.ofEquiv (ZMod p) e.toEquiv
  let W':=(cmInt n).map (Int.castRingHom R)
  let Wp:=(cmInt n).map (Int.castRingHom (ZMod p))
  have hr : W'.map (IsLocalRing.residue R)=Wp.map e.toRingHom := by
    dsimp [W',Wp]
    rw [WeierstrassCurve.map_map,WeierstrassCurve.map_map]
    congr 1 <;> exact RingHom.ext_int _ _
  have small (m:ℕ) (hm : 0 < m) (hmp : m < p) : (m:ZMod p)≠0 :=
    fun h=>(not_le_of_gt hmp) (Nat.le_of_dvd hm ((ZMod.natCast_eq_zero_iff m p).mp h))
  have hn : (n:ZMod p)≠0 := fun h=>hgood ((ZMod.natCast_eq_zero_iff n p).mp h)
  have h2:(2:ZMod p)≠0 := small 2 (by decide) (by omega)
  have hd:Wp.Δ≠0 := by
    dsimp [Wp]; rw [cmInt_map,curve_disc,show (64:ZMod p)=(2:ZMod p)^6 by norm_num]
    exact mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ hn)
  have hred:(W'.map (IsLocalRing.residue R)).Δ≠0 := by
    rw [hr,map_Δ]; exact (map_ne_zero e.toRingHom).mpr hd
  have hr2 : IsLocalRing.residue R (2:R)≠0 := by
    rw [map_ofNat]; intro h; exact h2 (e.injective (by simpa only [map_ofNat,map_zero] using h))
  have hpoly:=short_good_poly (L:=L) R W' hred hr2
    (by simp [W',cmInt,WeierstrassCurve.map]) (by simp [W',cmInt,WeierstrassCurve.map])
    (by simp [W',cmInt,WeierstrassCurve.map]) (by simp [W',cmInt,WeierstrassCurve.map])
  dsimp at hpoly
  have hc : Nat.card (IsLocalRing.ResidueField R)=p :=
    (Nat.card_congr e.symm.toEquiv).trans (Nat.card_zmod p)
  have hpc : Nat.card (W'.map (IsLocalRing.residue R)).toAffine.Point=Nat.card Wp.toAffine.Point := by
    rw [hr]; exact BSDPure.point_count_map_equiv e Wp hd
  rw [hc,hpc] at hpoly
  have hw : ((cmInt n).map (Int.castRingHom K)).baseChange L = W'.baseChange L := by
    dsimp [W']; rw [WeierstrassCurve.baseChange,WeierstrassCurve.baseChange,WeierstrassCurve.map_map,WeierstrassCurve.map_map]
    congr 1 <;> exact RingHom.ext_int _ _
  rw [hw,hpoly]
  rfl

theorem rat_native_short (p n:ℕ) (hp:p.Prime) (hlarge:2<p) (hgood:¬p∣n) :
    let v:=ratPlace p hp
    ((FearlessSquarefreeAnalytic.W n).baseChange (BSDLift.Fv v)).localPolynomial (BSDLift.Rv v) =
      1-C (traceInt p n)*X+C (p:ℤ)*X^2 := by
  dsimp
  rw [←cmInt_rat]
  exact degreeOne_short (ratPlace p hp) p n hp hlarge hgood (ratResidue p hp)


#print axioms degreeOne_short
#print axioms rat_native_short
end
end BSDExcept
