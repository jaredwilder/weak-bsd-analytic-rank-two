import Prime7ClassThreeGroup
import Mathlib
/-!
CERTIFY that the order-3 class's norm7 counterpart is truly a
MAXIMAL PRIME IDEAL, not just an invertible integral ideal with
arbitrarily named "prime". We prove its residue-field is F7 by
constructing a genuine ring hom Z[(1+sqrt -31)/2]→ZMod7,
ω↦5, then prove the exact kernel is (7,ω−5).
-/
namespace GPT6HardTrace
open GPT6GZKFullStrike GPT6CMClass31
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

def evalMod7Five : CMOrder31 →+* ZMod 7 where
  toFun z := ((z.re+5*z.im:ℤ):ZMod 7)
  map_zero' := by norm_num
  map_one' := by simp [QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
  map_add' x y := by
    change ((((x+y).re+5*(x+y).im:ℤ)):ZMod 7) = _
    rw [QuadraticAlgebra.re_add,QuadraticAlgebra.im_add]
    push_cast
    ring
  map_mul' x y := by
    change ((((x*y).re+5*(x*y).im:ℤ)):ZMod 7) = _
    rw [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]
    push_cast
    have h28 : (28:ZMod 7)=0 := by decide
    linear_combination -(x.im:ZMod 7)*(y.im:ZMod 7)*h28

theorem evalMod7Five_surjective : Function.Surjective evalMod7Five := by
  intro r
  obtain ⟨a,ha⟩:=ZMod.intCast_surjective r
  refine ⟨(⟨a,0⟩:CMOrder31),?_⟩
  simpa [evalMod7Five] using ha

theorem prime7over5_eq_ker :
  prime7over5 = RingHom.ker evalMod7Five := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro z hz
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    rcases hz with h7|hω
    · subst z
      change ((7:ℤ):ZMod 7)=0
      decide
    · subst z
      change (((-5+5*1:ℤ)):ZMod 7)=0
      norm_num [cmOmega,QuadraticAlgebra.re_sub,
        QuadraticAlgebra.im_sub,QuadraticAlgebra.re_ofNat,
        QuadraticAlgebra.im_ofNat]
  · intro z hz
    have hmod : (7:ℤ) ∣ z.re+5*z.im := by
      change (((z.re+5*z.im:ℤ)):ZMod 7)=0 at hz
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp hz
    obtain ⟨k,hk⟩:=hmod
    have hrepr : z = (k:CMOrder31)*7 +
       ((z.im:ℤ):CMOrder31)*(cmOmega-5) := by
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
    exact prime7over5.add_mem
      (prime7over5.mul_mem_left k
        (Ideal.subset_span (by simp [prime7over5])))
      (prime7over5.mul_mem_left (z.im:ℤ)
        (Ideal.subset_span (by simp [prime7over5])))

/-- Genuine F7 maximal ideal proof of the split p=7 Heegner class. -/
theorem actual_CM31_prime7_is_maximal : prime7over5.IsMaximal := by
   rw [prime7over5_eq_ker]
   exact RingHom.ker_isMaximal_of_surjective evalMod7Five
      evalMod7Five_surjective

#print axioms prime7over5_eq_ker
#print axioms actual_CM31_prime7_is_maximal
end GPT6HardTrace
