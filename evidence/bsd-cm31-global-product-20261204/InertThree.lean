import DegreeShort
namespace BSDExcept
open BSDLift WeierstrassCurve IsDedekindDomain Polynomial
open GPT6CM31AllInert GPT6CM31TrueMaximalOrderBridge GPT6CM31TrueF121
noncomputable section
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000
local instance : Fact (∀ r:ℚ,r^2 ≠ (-31:ℚ)+0*r) :=
  ⟨fun r h=>by nlinarith [sq_nonneg r]⟩
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

theorem h3inert : jacobiSym (-31:ℤ) 3 = -1 := by decide +kernel
def V3 := inertPlace 3 (by decide) h3inert
local notation "Q3" => QuadraticAlgebra (ZMod 3) (-31) 0
local instance : Fact (∀ r:ZMod 3,r^2≠(-31:ZMod 3)+0*r) := ⟨by decide +kernel⟩
local instance : Fintype Q3 := Fintype.ofEquiv (ZMod 3×ZMod 3) (QuadraticAlgebra.equivProd (-31:ZMod 3) 0).symm
local instance : CharP Q3 3 := CharP.of_ringHom_of_ne_zero (algebraMap (ZMod 3) Q3) 3 (by decide)

def e3 : Q3 ≃+* IsLocalRing.ResidueField (BSDLift.Rv V3) :=
  (discEquiv (by decide : (2:ZMod 3)≠0)).symm.trans
    ((true_CM31_actual_ringOfIntegers_modp_ring_equiv 3).symm.trans (residueEquiv V3))

theorem three_native :
    kPoly V3=1+C 6*X+C 9*X^2 := by
  classical
  let R:=BSDLift.Rv V3
  let L:=BSDLift.Fv V3
  letI : Fintype (IsLocalRing.ResidueField R) := Fintype.ofEquiv Q3 e3.toEquiv
  let W':=E2605Integral.map (Int.castRingHom R)
  let WQ:=curve (⟨(2605:ZMod 3),0⟩:Q3)
  have hn : (2605:ZMod 3)≠0 := by decide
  have hnQ : (⟨(2605:ZMod 3),0⟩:Q3)≠0 := fun h=>hn (congrArg QuadraticAlgebra.re h)
  have h2Q:(2:Q3)≠0 := by
    intro h
    have hh := congrArg QuadraticAlgebra.re h
    exact (by decide:(2:ZMod 3)≠0) hh
  have hdisc:WQ.Δ≠0 := by
    dsimp [WQ]; rw [curve_disc,show (64:Q3)=(2:Q3)^6 by norm_num]
    exact mul_ne_zero (pow_ne_zero _ h2Q) (pow_ne_zero _ hnQ)
  have hqmodel:E2605Integral.map (Int.castRingHom Q3)=WQ := by
    have hz : (⟨(2605:ZMod 3),0⟩:Q3)=(2605:Q3) := by
      apply QuadraticAlgebra.ext
      · exact (QuadraticAlgebra.re_natCast 2605).symm
      · exact (QuadraticAlgebra.im_natCast 2605).symm
    dsimp [WQ]; rw [hz]
    apply WeierstrassCurve.ext <;> simp [E2605Integral,curve,WeierstrassCurve.map] <;> norm_num
  have hr:W'.map (IsLocalRing.residue R)=WQ.map e3.toRingHom := by
    rw [←hqmodel]
    dsimp [W']; rw [WeierstrassCurve.map_map,WeierstrassCurve.map_map]
    congr 1 <;> exact RingHom.ext_int _ _
  have hred:(W'.map (IsLocalRing.residue R)).Δ≠0 := by
    rw [hr,map_Δ]; exact (map_ne_zero e3.toRingHom).mpr hdisc
  have hr2 : IsLocalRing.residue R (2:R)≠0 := by
    rw [map_ofNat]; intro h; exact h2Q (e3.injective (by simpa only [map_ofNat,map_zero] using h))
  have hpoly:=short_good_poly (L:=L) R W' hred hr2
    (by simp [W',E2605Integral,WeierstrassCurve.map]) (by simp [W',E2605Integral,WeierstrassCurve.map])
    (by simp [W',E2605Integral,WeierstrassCurve.map]) (by simp [W',E2605Integral,WeierstrassCurve.map])
  dsimp at hpoly
  have hW : W'.baseChange L=E2605_complete_model V3 := by
    dsimp [W',E2605_complete_model]
    rw [WeierstrassCurve.baseChange,WeierstrassCurve.map_map]
    congr 1 <;> exact RingHom.ext_int _ _
  have hcard : Nat.card (IsLocalRing.ResidueField R)=9 :=
    (Nat.card_congr e3.symm.toEquiv).trans (by rw [Nat.card_eq_fintype_card,BSDPure.card_quad (-31:ZMod 3) 0,ZMod.card]; decide)
  have hpc : Nat.card (W'.map (IsLocalRing.residue R)).toAffine.Point=Nat.card WQ.toAffine.Point := by
    rw [hr]; exact BSDPure.point_count_map_equiv e3 WQ hdisc
  have hchar:ringChar Q3≠2 := by rw [ringChar.eq Q3 3]; decide
  have hψ : (ZMod.stdAddChar : AddChar (ZMod 3) ℂ)≠1 := by
    simpa only [AddChar.mulShift_one] using (ZMod.isPrimitive_stdAddChar 3) (show (1:ZMod 3)≠0 from one_ne_zero)
  have hc := BSDPure.cm_count (-31:ZMod 3) 0 hchar h2Q (by rw [ZMod.card]) ZMod.stdAddChar hψ (2605:ZMod 3) hn
  rw [ZMod.card] at hc
  change Nat.card WQ.toAffine.Point=16 at hc
  rw [hW,hcard,hpc,hc] at hpoly
  unfold kPoly
  rw [true_CM31_GLOBAL_E2605_native_completion_exactly_same_model V3,hpoly]
  norm_num

#print axioms three_native
end
end BSDExcept
