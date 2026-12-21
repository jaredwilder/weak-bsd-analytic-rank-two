import SplitPlaces
namespace BSDLift
open WeierstrassCurve IsDedekindDomain Polynomial
open GPT6CM31TrueMaximalOrderBridge GPT6CM31TrueF121
noncomputable section
set_option maxHeartbeats 15000000
set_option maxRecDepth 20000
local instance : Fact (∀ r:ℚ,r^2 ≠ (-31:ℚ)+0*r) :=
  ⟨fun r h=>by nlinarith [sq_nonneg r]⟩

theorem trace_twist_split (p:ℕ) (hp:p.Prime) (d:ZMod p) (hd:d^2=(-31:ZMod p)) (hd0:d≠0)
    (hlarge:3<p) (hgood:¬p∣2605) :
    traceInt p 80755 = traceInt p 2605 := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  have hn : (2605:ZMod p)≠0 := fun h=>hgood ((ZMod.natCast_eq_zero_iff 2605 p).mp h)
  have h2:(2:ZMod p)≠0 := fun h=>(not_le_of_gt (show 2<p by omega)) (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp h))
  have hchar:ringChar (ZMod p)≠2 := by rw [ringChar.eq (ZMod p) p]; omega
  have hD0:(-31:ZMod p)≠0 := by rw [←hd]; exact pow_ne_zero _ hd0
  have hq : qc (ZMod p) (-31)=1 := by rw [←hd,qc_apply,quadraticChar_sq_one' hd0]; norm_num
  have h := twist_sum (-31:ZMod p) (2605:ZMod p) hD0
  rw [hq,one_mul] at h
  have hc : curve (80755:ZMod p)=curve ((-31:ZMod p)*2605) := by
    apply WeierstrassCurve.ext <;> simp [curve] <;> ring
  have hc1:=curve_count hchar h2 (2605:ZMod p) hn
  have hc2:=curve_count hchar h2 ((-31:ZMod p)*2605) (mul_ne_zero hD0 hn)
  rw [h,ZMod.card] at hc2
  rw [ZMod.card] at hc1
  unfold traceInt
  rw [cmInt_map,cmInt_map]
  change (p:ℤ)+1-(Nat.card (curve (80755:ZMod p)).toAffine.Point:ℤ) = ((p:ℤ)+1-(Nat.card (curve (2605:ZMod p)).toAffine.Point:ℤ))
  rw [hc]
  exact_mod_cast (show ((p:ℂ)+1-(Nat.card (curve ((-31:ZMod p)*2605)).toAffine.Point:ℂ)) =
      ((p:ℂ)+1-(Nat.card (curve (2605:ZMod p)).toAffine.Point:ℂ)) by linear_combination -hc2+hc1)

theorem split_twist_good (p:ℕ) (hp:p.Prime) (d:ZMod p) (hd:d^2=(-31:ZMod p)) (hd0:d≠0)
    (hgood:¬p∣2605) : ¬p∣80755 := by
  letI : Fact p.Prime := ⟨hp⟩
  intro h
  rw [show 80755=31*2605 by decide,hp.dvd_mul] at h
  rcases h with h|h
  · have hh:(31:ZMod p)=0 := (ZMod.natCast_eq_zero_iff 31 p).mpr h
    rw [hh,neg_zero] at hd
    exact (pow_ne_zero 2 hd0) hd
  · exact hgood h

theorem split_native_good (p:ℕ) (hp:p.Prime) (d:ZMod p) (hd:d^2=(-31:ZMod p))
    (h2:(2:ZMod p)≠0) (hd0:d≠0) (hlarge:3<p) (hgood:¬p∣2605) (b:Bool) :
    let V:=splitPlace p hp d hd h2 hd0 b
    (E2605_K31_GLOBAL.baseChange (BSDLift.Fv V)).localPolynomial (BSDLift.Rv V) =
      1-C (traceInt p 2605)*X+C (p:ℤ)*X^2 := by
  dsimp
  have hw : (cmInt 2605).map (Int.castRingHom GPT6CM31TrueMaximalOrderBridge.K)=E2605_K31_GLOBAL := by
    change (cmInt 2605).map (Int.castRingHom GPT6CM31TrueMaximalOrderBridge.K) = (FearlessSquarefreeAnalytic.W 2605).baseChange GPT6CM31TrueMaximalOrderBridge.K
    rw [←cmInt_rat]
    unfold WeierstrassCurve.baseChange
    rw [WeierstrassCurve.map_map]
    congr 1 <;> exact RingHom.ext_int _ _
  rw [←hw]
  exact degreeOne_native (splitPlace p hp d hd h2 hd0 b) p 2605 hp hlarge hgood
    (splitResidue p hp d hd h2 hd0 b)

theorem split_product_native (p:ℕ) (hp:p.Prime) (d:ZMod p) (hd:d^2=(-31:ZMod p))
    (h2:(2:ZMod p)≠0) (hd0:d≠0) (hlarge:3<p) (hgood:¬p∣2605) :
    let V1:=splitPlace p hp d hd h2 hd0 true
    let V2:=splitPlace p hp d hd h2 hd0 false
    let v:=ratPlace p hp
    (E2605_K31_GLOBAL.baseChange (BSDLift.Fv V1)).localPolynomial (BSDLift.Rv V1) *
    (E2605_K31_GLOBAL.baseChange (BSDLift.Fv V2)).localPolynomial (BSDLift.Rv V2) =
      ((FearlessSquarefreeAnalytic.W 2605).baseChange (BSDLift.Fv v)).localPolynomial (BSDLift.Rv v) *
      ((FearlessSquarefreeAnalytic.W 80755).baseChange (BSDLift.Fv v)).localPolynomial (BSDLift.Rv v) := by
  dsimp
  rw [split_native_good p hp d hd h2 hd0 hlarge hgood true,
    split_native_good p hp d hd h2 hd0 hlarge hgood false,
    rat_native_good p 2605 hp hlarge hgood,
    rat_native_good p 80755 hp hlarge (split_twist_good p hp d hd hd0 hgood),
    trace_twist_split p hp d hd hd0 hlarge hgood]

#print axioms trace_twist_split
#print axioms split_native_good
#print axioms split_product_native
end
end BSDLift
