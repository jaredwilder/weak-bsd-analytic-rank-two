import AllInert
namespace BSDLift
open WeierstrassCurve IsDedekindDomain Polynomial
open GPT6CM31AllInert GPT6CM31TrueMaximalOrderBridge GPT6CM31TrueF121
noncomputable section
set_option maxHeartbeats 15000000
set_option maxRecDepth 20000
local instance : Fact (∀ r:ℚ,r^2 ≠ (-31:ℚ)+0*r) :=
  ⟨fun r h=>by nlinarith [sq_nonneg r]⟩

theorem native_all_good_inert (p:ℕ) (hp:p.Prime) (hi:jacobiSym (-31:ℤ) p = -1)
    (hlarge:3<p) (hgood:¬p∣2605) :
    let V:=inertPlace p hp hi
    let a:ℤ := (p:ℤ)+1-Nat.card (E2605Integral.map (Int.castRingHom (ZMod p))).toAffine.Point
    (E2605_K31_GLOBAL.baseChange (BSDLift.Fv V)).localPolynomial (BSDLift.Rv V) =
      1-C (a^2-2*(p:ℤ))*X+C ((p:ℤ)^2)*X^2 := by
  classical
  dsimp
  let V:=inertPlace p hp hi
  let R:=BSDLift.Rv V
  let L:=BSDLift.Fv V
  letI : Fact p.Prime := ⟨hp⟩
  have hd : ¬IsSquare ((-31:ℤ):ZMod p) := ZMod.nonsquare_of_jacobiSym_eq_neg_one hi
  have hd' : ¬IsSquare (-31:ZMod p) := by simpa using hd
  letI : Fact (∀ r:ZMod p,r^2 ≠ (-31:ZMod p)+0*r) := ⟨fun r h=>hd' ⟨r,by simpa [pow_two] using h.symm⟩⟩
  let Q := QuadraticAlgebra (ZMod p) (-31) 0
  letI : Fintype Q := Fintype.ofEquiv (ZMod p×ZMod p) (QuadraticAlgebra.equivProd (-31:ZMod p) 0).symm
  letI : CharP Q p := CharP.of_ringHom_of_ne_zero (algebraMap (ZMod p) Q) p hp.ne_zero
  let e : Q ≃+* IsLocalRing.ResidueField R := (all_inert_residue p hp hi hlarge).some
  letI : Fintype (IsLocalRing.ResidueField R) := Fintype.ofEquiv Q e.toEquiv
  have hn : (2605:ZMod p)≠0 := fun h=>hgood ((ZMod.natCast_eq_zero_iff 2605 p).mp h)
  have h2:(2:ZMod p)≠0 := fun h=>(not_le_of_gt (show 2<p by omega)) (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp h))
  have smallQ (m:ℕ) (hm : 0 < m) (hmp : m < p) : (m:Q)≠0 := by
    intro he
    have hh := congrArg QuadraticAlgebra.re he
    rw [QuadraticAlgebra.re_natCast,QuadraticAlgebra.re_zero] at hh
    exact (not_le_of_gt hmp) (Nat.le_of_dvd hm ((ZMod.natCast_eq_zero_iff m p).mp hh))
  have h2Q:(2:Q)≠0 := smallQ 2 (by decide) (by omega)
  have h3Q:(3:Q)≠0 := smallQ 3 (by decide) hlarge
  have hF:ringChar (ZMod p)≠2 := by rw [ringChar.eq (ZMod p) p]; omega
  have hQ:ringChar Q≠2 := by rw [ringChar.eq Q p]; omega
  have hcount := quadratic_point_count (-31:ZMod p) hF hQ h2 h2Q hd' (2605:ZMod p) hn
  rw [ZMod.card] at hcount
  let W' := E2605Integral.map (Int.castRingHom R)
  let WQ := curve (⟨(2605:ZMod p),0⟩:Q)
  have hbase : E2605Integral.map (Int.castRingHom (ZMod p))=curve (2605:ZMod p) := by
    apply WeierstrassCurve.ext <;> simp [E2605Integral,curve,WeierstrassCurve.map] <;> norm_num
  have hqmodel : E2605Integral.map (Int.castRingHom Q)=WQ := by
    have hz : (⟨(2605:ZMod p),0⟩:Q)=(2605:Q) := by
      apply QuadraticAlgebra.ext
      · exact (QuadraticAlgebra.re_natCast 2605).symm
      · exact (QuadraticAlgebra.im_natCast 2605).symm
    dsimp [WQ]
    rw [hz]
    apply WeierstrassCurve.ext <;> simp [E2605Integral,curve,WeierstrassCurve.map] <;> norm_num
  have hr : W'.map (IsLocalRing.residue R)=WQ.map e.toRingHom := by
    rw [←hqmodel]
    dsimp [W']
    rw [WeierstrassCurve.map_map,WeierstrassCurve.map_map]
    congr 1 <;> exact RingHom.ext_int _ _
  have hnQ : (⟨(2605:ZMod p),0⟩:Q)≠0 := fun h=>hn (congrArg QuadraticAlgebra.re h)
  have hdisc : WQ.Δ≠0 := by
    dsimp [WQ]; rw [curve_disc,show (64:Q)=(2:Q)^6 by norm_num]
    exact mul_ne_zero (pow_ne_zero _ h2Q) (pow_ne_zero _ hnQ)
  have hred : (W'.map (IsLocalRing.residue R)).Δ≠0 := by
    rw [hr,map_Δ]; exact (map_ne_zero e.toRingHom).mpr hdisc
  have hr2 : IsLocalRing.residue R (2:R)≠0 := by
    rw [map_ofNat]; intro h; exact h2Q (e.injective (by simpa only [map_ofNat,map_zero] using h))
  have hr3 : IsLocalRing.residue R (3:R)≠0 := by
    rw [map_ofNat]; intro h; exact h3Q (e.injective (by simpa only [map_ofNat,map_zero] using h))
  have hpoly := native_good_poly (L:=L) R W' hred hr2 hr3
  dsimp at hpoly
  have hW : W'.baseChange L=E2605_complete_model V := by
    dsimp [W',E2605_complete_model]
    rw [WeierstrassCurve.baseChange,WeierstrassCurve.map_map]
    congr 1 <;> exact RingHom.ext_int _ _
  have hcard : Nat.card (IsLocalRing.ResidueField R)=p*p :=
    (Nat.card_congr e.symm.toEquiv).trans (by
      rw [Nat.card_eq_fintype_card,BSDPure.card_quad (-31:ZMod p) 0,ZMod.card,pow_two])
  have hpc : Nat.card (W'.map (IsLocalRing.residue R)).toAffine.Point=Nat.card WQ.toAffine.Point := by
    rw [hr]; exact BSDPure.point_count_map_equiv e WQ hdisc
  rw [hW,hcard,hpc] at hpoly
  rw [true_CM31_GLOBAL_E2605_native_completion_exactly_same_model V,hpoly]
  rw [←hbase] at hcount
  change (Nat.card WQ.toAffine.Point:ℤ)=_ at hcount
  rw [hcount]
  push_cast
  have he : (p:ℤ)*(p:ℤ)+1-((p:ℤ)+1)^2+((p:ℤ)+1-(Nat.card (E2605Integral.map (Int.castRingHom (ZMod p))).toAffine.Point:ℤ))^2 = ((p:ℤ)+1-(Nat.card (E2605Integral.map (Int.castRingHom (ZMod p))).toAffine.Point:ℤ))^2-2*(p:ℤ) := by ring
  rw [show (p:ℤ)*(p:ℤ)+1-(((p:ℤ)+1)^2-((p:ℤ)+1-(Nat.card (E2605Integral.map (Int.castRingHom (ZMod p))).toAffine.Point:ℤ))^2) = ((p:ℤ)+1-(Nat.card (E2605Integral.map (Int.castRingHom (ZMod p))).toAffine.Point:ℤ))^2-2*(p:ℤ) by ring, ←pow_two (p:ℤ)]

#print axioms native_all_good_inert
end
end BSDLift
