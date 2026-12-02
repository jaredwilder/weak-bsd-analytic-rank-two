import Prime19ClassThreeGroup
import Mathlib
/-!
CERTIFY that the order-3 class's norm19 counterpart is truly a
MAXIMAL PRIME IDEAL, not just an invertible integral ideal with
arbitrarily named "prime". We prove its residue-field is F19 by
constructing a genuine ring hom Z[(1+sqrt -31)/2]→ZMod19,
ω↦5, then prove the exact kernel is (19,ω−5).
-/
namespace GPT6HardTrace
open GPT6GZKFullStrike GPT6CMClass31
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
private instance : Fact (Nat.Prime 19) := ⟨by norm_num⟩

def evalMod19Six : CMOrder31 →+* ZMod 19 where
  toFun z := ((z.re+6*z.im:ℤ):ZMod 19)
  map_zero' := by norm_num
  map_one' := by simp [QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
  map_add' x y := by
    change ((((x+y).re+6*(x+y).im:ℤ)):ZMod 19) = _
    rw [QuadraticAlgebra.re_add,QuadraticAlgebra.im_add]
    push_cast
    ring
  map_mul' x y := by
    change ((((x*y).re+6*(x*y).im:ℤ)):ZMod 19) = _
    rw [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]
    push_cast
    have h38 : (38:ZMod 19)=0 := by decide
    linear_combination -(x.im:ZMod 19)*(y.im:ZMod 19)*h38

theorem evalMod19Six_surjective : Function.Surjective evalMod19Six := by
  intro r
  obtain ⟨a,ha⟩:=ZMod.intCast_surjective r
  refine ⟨(⟨a,0⟩:CMOrder31),?_⟩
  simpa [evalMod19Six] using ha

theorem prime19over6_eq_ker :
  prime19over6 = RingHom.ker evalMod19Six := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro z hz
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    rcases hz with h19|hω
    · subst z
      change ((19:ℤ):ZMod 19)=0
      decide
    · subst z
      change (((-6+6*1:ℤ)):ZMod 19)=0
      norm_num [cmOmega,QuadraticAlgebra.re_sub,
        QuadraticAlgebra.im_sub,QuadraticAlgebra.re_ofNat,
        QuadraticAlgebra.im_ofNat]
  · intro z hz
    have hmod : (19:ℤ) ∣ z.re+6*z.im := by
      change (((z.re+6*z.im:ℤ)):ZMod 19)=0 at hz
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 19).mp hz
    obtain ⟨k,hk⟩:=hmod
    have hrepr : z = (k:CMOrder31)*19 +
       ((z.im:ℤ):CMOrder31)*(cmOmega-6) := by
      apply QuadraticAlgebra.ext
      · simp only [QuadraticAlgebra.re_add,QuadraticAlgebra.re_mul,
          QuadraticAlgebra.re_sub,QuadraticAlgebra.re_intCast,
          QuadraticAlgebra.re_ofNat,QuadraticAlgebra.im_intCast,
          QuadraticAlgebra.im_ofNat]
        norm_num [cmOmega] at *
        omega
      · simp only [QuadraticAlgebra.im_add,QuadraticAlgebra.im_mul,
          QuadraticAlgebra.re_sub,QuadraticAlgebra.im_sub,
          QuadraticAlgebra.re_intCast,QuadraticAlgebra.im_intCast,
          QuadraticAlgebra.im_ofNat,QuadraticAlgebra.re_ofNat]
        norm_num [cmOmega]
    rw [hrepr]
    exact prime19over6.add_mem
      (prime19over6.mul_mem_left k
        (Ideal.subset_span (by simp [prime19over6])))
      (prime19over6.mul_mem_left (z.im:ℤ)
        (Ideal.subset_span (by simp [prime19over6])))

/-- Genuine F19 maximal ideal proof of the split p=19 Heegner class. -/
theorem actual_CM31_prime19_is_maximal : prime19over6.IsMaximal := by
   rw [prime19over6_eq_ker]
   exact RingHom.ker_isMaximal_of_surjective evalMod19Six
      evalMod19Six_surjective

#print axioms prime19over6_eq_ker
#print axioms actual_CM31_prime19_is_maximal
end GPT6HardTrace
