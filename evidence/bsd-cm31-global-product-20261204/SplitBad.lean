import ExplicitSplit
namespace BSDExcept
open BSDLift WeierstrassCurve IsDedekindDomain IsDiscreteValuationRing WithZero Polynomial
open GPT6CM31TrueMaximalOrderBridge GPT6CM31TrueF121
noncomputable section
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000
local instance : Fact (∀ r:ℚ,r^2 ≠ (-31:ℚ)+0*r) :=
  ⟨fun r h=>by nlinarith [sq_nonneg r]⟩
variable (p:ℕ) (hp:p.Prime) (e:(OK ⧸ IK p) ≃+* (ZMod p×ZMod p)) (b:Bool)
local notation "V" => qSplitPlace p hp e b
local notation "R" => BSDLift.Rv V
local notation "L" => BSDLift.Fv V
local notation "v" => HeightOneSpectrum.valuation L (maximalIdeal R)

theorem split_unit (m:ℕ) (hm:¬p∣m) : v (m:L)=1 := by
  letI : Fact p.Prime := ⟨hp⟩
  let er:=qSplitResidue p hp e b
  letI : Fintype (IsLocalRing.ResidueField R) := Fintype.ofEquiv (ZMod p) er.toEquiv
  classical
  have hr : IsLocalRing.residue R (m:R)≠0 := by
    intro he
    have hh : er (m:ZMod p)=0 := by simpa only [map_natCast] using he
    exact hm ((ZMod.natCast_eq_zero_iff m p).mp (er.injective (hh.trans er.map_zero.symm)))
  simpa only [map_natCast] using val_unit_of_residue R _ hr

theorem k_model (w:HeightOneSpectrum OK) :
    E2605_K31_GLOBAL.baseChange (BSDLift.Fv w)=curve (2605:BSDLift.Fv w) := by
  rw [true_CM31_GLOBAL_E2605_native_completion_exactly_same_model w]
  unfold E2605_complete_model
  apply WeierstrassCurve.ext <;> norm_num [E2605Integral,curve,WeierstrassCurve.map]

theorem split_bad_odd (h2:p≠2) (m:ℕ) (hn:2605=p*m) (hm:¬p∣m) :
    kPoly V=1 := by
  have hv := split_complete_val p hp e b
  change v (p:L)=exp (-1:ℤ) at hv
  have hu := split_unit p hp e b m hm
  have hu2 := split_unit p hp e b 2 (fun h=>h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
  unfold kPoly
  rw [k_model]
  apply cm_additive_poly R _ (-6) _ (by decide)
  rw [curve_disc,show (2605:L)=(p:L)*(m:L) by exact_mod_cast (congrArg (fun x:ℕ => (x:L)) hn),
    show (64:L)=(2:L)^6 by norm_num,map_mul,map_pow,map_pow,map_mul,hv,hu,mul_one]
  rw [show v (2:L)=1 by simpa only [Nat.cast_ofNat] using hu2,one_pow,one_mul,←WithZero.exp_nsmul]
  norm_num

theorem split_bad_two (b:Bool) :
    kPoly (qSplitPlace 2 Nat.prime_two e2 b)=1 := by
  let V2:=qSplitPlace 2 Nat.prime_two e2 b
  let R2:=BSDLift.Rv V2
  let L2:=BSDLift.Fv V2
  have hv := split_complete_val 2 Nat.prime_two e2 b
  have hu:=split_unit 2 Nat.prime_two e2 b 2605 (by decide)
  unfold kPoly
  rw [k_model]
  apply cm_additive_poly R2 _ (-6) _ (by decide)
  rw [curve_disc,show (64:L2)=(2:L2)^6 by norm_num,map_mul,map_pow,map_pow]
  have hv' : HeightOneSpectrum.valuation L2 (maximalIdeal R2) (2:L2)=exp (-1:ℤ) := by simpa only [Nat.cast_ofNat] using hv
  have hu' : HeightOneSpectrum.valuation L2 (maximalIdeal R2) (2605:L2)=1 := by simpa only [Nat.cast_ofNat] using hu
  rw [hv',hu',one_pow,mul_one,←WithZero.exp_nsmul]
  norm_num

theorem split_bad_five (b:Bool) : kPoly (qSplitPlace 5 (by decide) e5 b)=1 :=
  split_bad_odd 5 (by decide) e5 b (by decide) 521 (by decide) (by decide)

theorem split_bad_521 (b:Bool) : kPoly (qSplitPlace 521 (by decide) e521 b)=1 :=
  split_bad_odd 521 (by decide) e521 b (by decide) 5 (by decide) (by decide)

#print axioms split_bad_odd
#print axioms split_bad_two
#print axioms split_bad_five
#print axioms split_bad_521
end
end BSDExcept
