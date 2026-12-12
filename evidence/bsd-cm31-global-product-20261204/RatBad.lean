import Additive
namespace BSDExcept
open BSDLift WeierstrassCurve IsDedekindDomain IsDiscreteValuationRing WithZero NumberField
open FearlessSquarefreeCoeff
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

theorem rat_model (p n:ℕ) (hp:p.Prime) :
    (FearlessSquarefreeAnalytic.W n).baseChange (BSDLift.Fv (ratPlace p hp)) =
      curve (n:BSDLift.Fv (ratPlace p hp)) := by
  rw [←cmInt_rat]
  unfold WeierstrassCurve.baseChange
  rw [WeierstrassCurve.map_map,show (algebraMap ℚ (BSDLift.Fv (ratPlace p hp))).comp (Int.castRingHom ℚ) = Int.castRingHom _ by exact RingHom.ext_int _ _,cmInt_map]

theorem rat_ideal_int (p:ℕ) (hp:p.Prime) :
    (ratPlace p hp).asIdeal = Ideal.span {((p:ℤ):RingOfIntegers ℚ)} := by
  change Ideal.span {(p:RingOfIntegers ℚ)} = _
  push_cast
  rfl

theorem rat_unit (p:ℕ) (hp:p.Prime) (m:ℕ) (hm:¬p∣m) :
    HeightOneSpectrum.valuation (BSDLift.Fv (ratPlace p hp)) (maximalIdeal (BSDLift.Rv (ratPlace p hp))) (m:BSDLift.Fv (ratPlace p hp))=1 := by
  letI : Fact p.Prime := ⟨hp⟩
  let e:=ratResidue p hp
  letI : Fintype (IsLocalRing.ResidueField (BSDLift.Rv (ratPlace p hp))) := Fintype.ofEquiv (ZMod p) e.toEquiv
  classical
  have hr : IsLocalRing.residue (BSDLift.Rv (ratPlace p hp)) (m:BSDLift.Rv (ratPlace p hp))≠0 := by
    intro he
    have hh : e (m:ZMod p)=0 := by simpa only [map_natCast] using he
    exact hm ((ZMod.natCast_eq_zero_iff m p).mp (e.injective (hh.trans e.map_zero.symm)))
  simpa only [map_natCast] using val_unit_of_residue (L:=BSDLift.Fv (ratPlace p hp)) _ _ hr

theorem rat_bad_odd (p n m:ℕ) (hp:p.Prime) (h2:p≠2) (h3:p≠3)
    (hn:n=p*m) (hm:¬p∣m) :
    ((FearlessSquarefreeAnalytic.W n).baseChange (BSDLift.Fv (ratPlace p hp))).localPolynomial (BSDLift.Rv (ratPlace p hp))=1 := by
  have h := En_vals_at_odd (ratPlace p hp) p hp (n:ℤ) (m:ℤ) (by exact_mod_cast hn) (by exact_mod_cast hm) h2 h3 (rat_ideal_int p hp)
  have he : (EnQ (n:ℤ)).baseChange (BSDLift.Fv (ratPlace p hp)) =
      (FearlessSquarefreeAnalytic.W n).baseChange (BSDLift.Fv (ratPlace p hp)) := by rfl
  rw [he,rat_model p n hp] at h
  rw [rat_model p n hp]
  exact cm_additive_poly _ _ (-6) h.1 (by decide)

theorem rat_bad_two (n:ℕ) (hn:¬2∣n) :
    ((FearlessSquarefreeAnalytic.W n).baseChange (BSDLift.Fv (ratPlace 2 Nat.prime_two))).localPolynomial (BSDLift.Rv (ratPlace 2 Nat.prime_two))=1 := by
  let v:=ratPlace 2 Nat.prime_two
  let R:=BSDLift.Rv v
  let L:=BSDLift.Fv v
  have h2 := dvr_val_prime v 2 Nat.prime_two (rat_ideal_int 2 Nat.prime_two)
  have hu := rat_unit 2 Nat.prime_two n hn
  rw [rat_model 2 n Nat.prime_two]
  apply cm_additive_poly R _ (-6) _ (by decide)
  rw [curve_disc,show (64:L)=(2:L)^6 by norm_num,map_mul,map_pow,map_pow]
  change (HeightOneSpectrum.valuation L (maximalIdeal R) (2:L))^6*(HeightOneSpectrum.valuation L (maximalIdeal R) (n:L))^6=_
  have h2' : HeightOneSpectrum.valuation L (maximalIdeal R) (2:L)=exp (-1:ℤ) := by simpa only [Nat.cast_ofNat] using h2
  rw [h2',hu,one_pow,mul_one,←WithZero.exp_nsmul]
  norm_num

theorem rat_product_two : ratProduct 2 Nat.prime_two=1 := by
  unfold ratProduct
  dsimp only
  rw [rat_bad_two 2605 (by decide),rat_bad_two 80755 (by decide),mul_one]

theorem rat_product_five : ratProduct 5 (by decide)=1 := by
  unfold ratProduct
  dsimp only
  rw [rat_bad_odd 5 2605 521 (by decide) (by decide) (by decide) (by decide) (by decide),
      rat_bad_odd 5 80755 16151 (by decide) (by decide) (by decide) (by decide) (by decide),mul_one]

theorem rat_product_521 : ratProduct 521 (by decide)=1 := by
  unfold ratProduct
  dsimp only
  rw [rat_bad_odd 521 2605 5 (by decide) (by decide) (by decide) (by decide) (by decide),
      rat_bad_odd 521 80755 155 (by decide) (by decide) (by decide) (by decide) (by decide),mul_one]

theorem rat_twist_31 (hp : Nat.Prime 31) : ((FearlessSquarefreeAnalytic.W 80755).baseChange (BSDLift.Fv (ratPlace 31 hp))).localPolynomial (BSDLift.Rv (ratPlace 31 hp))=1 := by
  apply rat_bad_odd 31 80755 2605 <;> decide

#print axioms rat_bad_odd
#print axioms rat_bad_two
#print axioms rat_product_two
#print axioms rat_product_five
#print axioms rat_product_521
#print axioms rat_twist_31
end
end BSDExcept
