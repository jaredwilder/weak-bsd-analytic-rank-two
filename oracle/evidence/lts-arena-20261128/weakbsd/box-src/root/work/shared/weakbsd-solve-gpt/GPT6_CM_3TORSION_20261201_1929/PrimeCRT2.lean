import PrimeNonprincipal
import Mathlib
/-!
EXACT CLASS-GROUP INPUT: two conjugate prime ideals over 2 in CM order
O=Z[(1+sqrt(-31))/2]. Their sum is the unit ideal, their intersection
and product are the principal ideal (2), and the quotient by each prime
is the exact field F2. Actual 2-splitting, not numerology.
-/
namespace GPT6CMClass31
open GPT6GZKFullStrike
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

def evalMod2One : CMOrder31 →+* ZMod 2 where
  toFun z := ((z.re+z.im : ℤ):ZMod 2)
  map_zero' := by norm_num
  map_one' := by simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_add' x y := by
    change ((((x+y).re+(x+y).im:ℤ)):ZMod 2) = _
    rw [QuadraticAlgebra.re_add,QuadraticAlgebra.im_add]
    push_cast
    ring
  map_mul' x y := by
    change ((((x*y).re+(x*y).im:ℤ)):ZMod 2) = _
    rw [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]
    push_cast
    have h8 : (8:ZMod 2)=0 := by decide
    rw [show (-8:ZMod 2)=0 by decide]
    ring

def conjugatePrimeTwoIdeal : Ideal CMOrder31 := RingHom.ker evalMod2One

theorem evalMod2_surj : Function.Surjective evalMod2 := by
  intro r
  obtain ⟨a,ha⟩ := ZMod.intCast_surjective r
  refine ⟨(⟨a,0⟩:CMOrder31), ?_⟩
  change (a:ZMod 2)=r
  exact ha

theorem evalMod2One_surj : Function.Surjective evalMod2One := by
  intro r
  obtain ⟨a,ha⟩ := ZMod.intCast_surjective r
  refine ⟨(⟨a,0⟩:CMOrder31), ?_⟩
  simpa [evalMod2One] using ha

/-- Genuine MAXIMAL prime ideal with residue field exactly F2. -/
theorem primeTwo_maximal : primeTwoIdeal.IsMaximal :=
  RingHom.ker_isMaximal_of_surjective evalMod2 evalMod2_surj

theorem conjugatePrimeTwo_maximal : conjugatePrimeTwoIdeal.IsMaximal :=
  RingHom.ker_isMaximal_of_surjective evalMod2One evalMod2One_surj

private theorem conjugate_mem_iff (z:CMOrder31) :
  z ∈ conjugatePrimeTwoIdeal ↔ (2:ℤ) ∣ z.re+z.im := by
  change (((z.re+z.im:ℤ)):ZMod 2)=0 ↔ _
  exact ZMod.intCast_zmod_eq_zero_iff_dvd _ 2

/-- CM Galois conjugation sends the two prime ideals above 2
into each other, without assuming any abstract Galois theory. -/
theorem conjugate_prime_two_membership (z:CMOrder31) :
  z ∈ primeTwoIdeal ↔ cmConjugate z ∈ conjugatePrimeTwoIdeal := by
  change ((z.re:ZMod 2)=0) ↔
    ((((cmConjugate z).re+(cmConjugate z).im:ℤ)):ZMod 2)=0
  have h : (cmConjugate z).re+(cmConjugate z).im=z.re := by
    simp [cmConjugate]
  rw [h]

private theorem omega_in_primeTwo : cmOmega ∈ primeTwoIdeal := by
  change ((cmOmega.re:ℤ):ZMod 2)=0
  norm_num [cmOmega]

private theorem one_sub_omega_in_conjPrime :
    (1:CMOrder31)-cmOmega ∈ conjugatePrimeTwoIdeal := by
  change ((((1-cmOmega:CMOrder31).re+(1-cmOmega:CMOrder31).im:ℤ)):ZMod 2)=0
  norm_num [cmOmega, QuadraticAlgebra.re_sub,QuadraticAlgebra.im_sub,
    QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]

theorem conjugate_primes_comaximal :
    primeTwoIdeal ⊔ conjugatePrimeTwoIdeal = ⊤ := by
  apply (Ideal.eq_top_iff_one _).mpr
  apply Submodule.mem_sup.mpr
  refine ⟨cmOmega, omega_in_primeTwo,
    1-cmOmega, one_sub_omega_in_conjPrime, ?_⟩
  ring

/-- Principal integer 2 ideal membership is EXACTLY even real and
imaginary coefficients in the integral CM basis {1,omega}. -/
theorem two_span_iff_even_coordinates (z:CMOrder31) :
  z ∈ Ideal.span {(2:CMOrder31)} ↔ (2:ℤ) ∣ z.re ∧ (2:ℤ) ∣ z.im := by
  constructor
  · intro h
    obtain ⟨u,hu⟩ := Ideal.mem_span_singleton'.1 h
    have hr := congrArg QuadraticAlgebra.re hu
    have hi := congrArg QuadraticAlgebra.im hu
    have hr' : 2*u.re=z.re := by
      simpa [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_ofNat,
        QuadraticAlgebra.im_ofNat, mul_comm] using hr
    have hi' : 2*u.im=z.im := by
      simpa [QuadraticAlgebra.im_mul, QuadraticAlgebra.re_ofNat,
        QuadraticAlgebra.im_ofNat, mul_comm] using hi
    exact ⟨⟨u.re,hr'.symm⟩,⟨u.im,hi'.symm⟩⟩
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    apply Ideal.mem_span_singleton'.2
    refine ⟨(⟨a,b⟩:CMOrder31), ?_⟩
    apply QuadraticAlgebra.ext
    · simpa [QuadraticAlgebra.re_mul,QuadraticAlgebra.re_ofNat,
        QuadraticAlgebra.im_ofNat, mul_comm] using ha.symm
    · simpa [QuadraticAlgebra.im_mul,QuadraticAlgebra.re_ofNat,
        QuadraticAlgebra.im_ofNat, mul_comm] using hb.symm

theorem conjugate_prime_intersection_two :
    primeTwoIdeal ⊓ conjugatePrimeTwoIdeal =
       Ideal.span {(2:CMOrder31)} := by
  ext z
  rw [Submodule.mem_inf, mem_primeTwo_iff, conjugate_mem_iff,
    two_span_iff_even_coordinates]
  constructor
  · rintro ⟨hr,hrh⟩
    exact ⟨hr, by
      have h := dvd_sub hrh hr
      simpa only [add_sub_cancel_left] using h⟩
  · rintro ⟨hr,hi⟩
    exact ⟨hr, dvd_add hr hi⟩

/-- EXACT splitting of 2 in the actual -31 quadratic order. -/
theorem prime_two_factorization :
    primeTwoIdeal * conjugatePrimeTwoIdeal =
      Ideal.span {(2:CMOrder31)} := by
  rw [Ideal.mul_eq_inf_of_coprime conjugate_primes_comaximal]
  exact conjugate_prime_intersection_two

#print axioms primeTwo_maximal
#print axioms conjugatePrimeTwo_maximal
#print axioms conjugate_prime_two_membership
#print axioms conjugate_primes_comaximal
#print axioms conjugate_prime_intersection_two
#print axioms prime_two_factorization
end GPT6CMClass31
