import DegreeOne
/-! Native Euler denominator identity at every good inert prime p>3. -/
namespace BSDLift
open WeierstrassCurve IsDedekindDomain Polynomial
open GPT6CM31TrueMaximalOrderBridge GPT6CM31TrueF121
noncomputable section
set_option maxHeartbeats 15000000
set_option maxRecDepth 20000
local instance : Fact (∀ r:ℚ,r^2 ≠ (-31:ℚ)+0*r) :=
  ⟨fun r h=>by nlinarith [sq_nonneg r]⟩

theorem twist_sum {F:Type*} [Field F] [Fintype F] [DecidableEq F] (d n:F) (hd:d≠0) :
    S (d*n)=qc F d * S n := by
  unfold S
  calc
    _ = ∑ x:F,qc F ((d*x)^3-(d*n)^2*(d*x)) :=
      (Fintype.sum_bijective (fun x=>d*x) (Equiv.mulLeft₀ d hd).bijective _ _ (fun x=>rfl)).symm
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      rw [show (d*x)^3-(d*n)^2*(d*x)=d^3*(x^3-n^2*x) by ring,map_mul,map_pow]
      have h : qc F d ^ 2=1 := by rw [←MulChar.pow_apply' _ (by decide:(2:ℕ)≠0),qc_sq,MulChar.one_apply (isUnit_iff_ne_zero.mpr hd)]
      rw [pow_succ,h,one_mul]

theorem trace_twist_inert (p:ℕ) (hp:p.Prime) (hi:jacobiSym (-31:ℤ) p = -1)
    (hlarge:3<p) (hgood:¬p∣2605) :
    traceInt p 80755 = -traceInt p 2605 := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  have hn : (2605:ZMod p)≠0 := fun h=>hgood ((ZMod.natCast_eq_zero_iff 2605 p).mp h)
  have h2:(2:ZMod p)≠0 := fun h=>(not_le_of_gt (show 2<p by omega)) (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp h))
  have hchar:ringChar (ZMod p)≠2 := by rw [ringChar.eq (ZMod p) p]; omega
  have hd : ¬IsSquare (-31:ZMod p) := by
    simpa using ZMod.nonsquare_of_jacobiSym_eq_neg_one hi
  have hd0:(-31:ZMod p)≠0 := by intro h; apply hd; rw [h]; exact ⟨0,by simp⟩
  have hq : qc (ZMod p) (-31)=-1 := by rw [qc_apply,quadraticChar_neg_one_iff_not_isSquare.mpr hd]; norm_num
  have h := twist_sum (-31:ZMod p) (2605:ZMod p) hd0
  rw [hq,neg_one_mul] at h
  have hc : curve (80755:ZMod p)=curve ((-31:ZMod p)*2605) := by
    apply WeierstrassCurve.ext <;> simp [curve] <;> ring
  have hc1:=curve_count hchar h2 (2605:ZMod p) hn
  have hc2:=curve_count hchar h2 ((-31:ZMod p)*2605) (mul_ne_zero hd0 hn)
  rw [h,ZMod.card] at hc2
  rw [ZMod.card] at hc1
  unfold traceInt
  rw [cmInt_map,cmInt_map]
  change (p:ℤ)+1-(Nat.card (curve (80755:ZMod p)).toAffine.Point:ℤ) = -((p:ℤ)+1-(Nat.card (curve (2605:ZMod p)).toAffine.Point:ℤ))
  rw [hc]
  exact_mod_cast (show ((p:ℂ)+1-(Nat.card (curve ((-31:ZMod p)*2605)).toAffine.Point:ℂ)) =
      -((p:ℂ)+1-(Nat.card (curve (2605:ZMod p)).toAffine.Point:ℂ)) by linear_combination -hc2-hc1)

theorem twist_good (p:ℕ) (hp:p.Prime) (hi:jacobiSym (-31:ℤ) p = -1) (hgood:¬p∣2605) : ¬p∣80755 := by
  letI : Fact p.Prime := ⟨hp⟩
  have hd : ¬IsSquare (-31:ZMod p) := by simpa using ZMod.nonsquare_of_jacobiSym_eq_neg_one hi
  intro h
  rw [show 80755=31*2605 by decide,hp.dvd_mul] at h
  rcases h with h|h
  · have hh:(31:ZMod p)=0 := (ZMod.natCast_eq_zero_iff 31 p).mpr h
    apply hd
    rw [hh,neg_zero]
    exact ⟨0,by simp⟩
  · exact hgood h

theorem inert_product_native (p:ℕ) (hp:p.Prime) (hi:jacobiSym (-31:ℤ) p = -1)
    (hlarge:3<p) (hgood:¬p∣2605) :
    let V:=inertPlace p hp hi
    let v:=ratPlace p hp
    ((E2605_K31_GLOBAL.baseChange (BSDLift.Fv V)).localPolynomial (BSDLift.Rv V)).comp (X^2) =
      ((FearlessSquarefreeAnalytic.W 2605).baseChange (BSDLift.Fv v)).localPolynomial (BSDLift.Rv v) *
      ((FearlessSquarefreeAnalytic.W 80755).baseChange (BSDLift.Fv v)).localPolynomial (BSDLift.Rv v) := by
  dsimp
  rw [native_all_good_inert p hp hi hlarge hgood,rat_native_good p 2605 hp hlarge hgood,
    rat_native_good p 80755 hp hlarge (twist_good p hp hi hgood),trace_twist_inert p hp hi hlarge hgood]
  have h : cmInt 2605 = E2605Integral := rfl
  unfold traceInt
  rw [h]
  simp only [Polynomial.add_comp,Polynomial.sub_comp,Polynomial.mul_comp,Polynomial.pow_comp,
    Polynomial.one_comp,Polynomial.natCast_comp,Polynomial.C_comp,Polynomial.X_comp, map_sub,map_pow,map_mul,map_ofNat,map_neg]
  rw [show (2:Polynomial ℤ) = C 2 by simp, C_comp]
  simp only [map_ofNat]
  ring

#print axioms twist_sum
#print axioms trace_twist_inert
#print axioms inert_product_native
end
end BSDLift
