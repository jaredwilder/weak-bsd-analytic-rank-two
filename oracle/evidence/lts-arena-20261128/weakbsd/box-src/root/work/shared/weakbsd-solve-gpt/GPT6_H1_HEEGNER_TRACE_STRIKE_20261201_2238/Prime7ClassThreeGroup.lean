import Prime7ClassThreeArithmetic
import ClassThreeOrbit
import Mathlib
/-!
MAIN cross-domain K=Q(sqrt -31) class-7 Hecke prime theorem:
Q7=(7,omega-5) has a FULL invertible fractional ideal and its class
is exactly the inverse/square of P2=(2,omega) with order 3.
Not just form-class labels: genuine Mathlib ClassGroup O_-31 elements.
-/
namespace GPT6HardTrace
open GPT6GZKFullStrike GPT6CMClass31
open scoped nonZeroDivisors
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem cm_omega_plus_two_ne_zero :
  (cmOmega+2:CMOrder31)≠0 := by
  intro h
  have him := congrArg QuadraticAlgebra.im h
  norm_num [cmOmega,QuadraticAlgebra.im_add,
    QuadraticAlgebra.im_ofNat,QuadraticAlgebra.im_zero] at him

/-- Actual principal fractional ideal (ω+2) has a multiplicative inverse. -/
theorem actual_CM31_prime7_fractional_principal_unit :
  IsUnit (((Ideal.span {cmOmega+2}):Ideal CMOrder31):CMFracIdeal) := by
  apply isUnit_iff_exists_inv.mpr
  refine ⟨(((Ideal.span {cmOmega+2}):Ideal CMOrder31):CMFracIdeal)⁻¹, ?_⟩
  exact FractionalIdeal.coe_ideal_span_singleton_mul_inv
    CMFrac cm_omega_plus_two_ne_zero

/-- Actual p=7 integral prime factorization moved into fractional ideals,
using the independent true p=2 class-3 prime instead of an assumed
Dedekind class-group isomorphism. -/
theorem actual_CM31_prime2_prime7_fractional_product :
  ((primeTwoIdeal:Ideal CMOrder31):CMFracIdeal) *
  ((prime7over5:Ideal CMOrder31):CMFracIdeal) =
  (((Ideal.span {cmOmega+2}):Ideal CMOrder31):CMFracIdeal) := by
  rw [←FractionalIdeal.coeIdeal_mul]
  rw [←peer_generator_ideal_eq_our_kernel_prime]
  exact congrArg (fun I:Ideal CMOrder31 => (I:CMFracIdeal))
    actual_CM31_prime2_times_prime7_is_principal

/-- New genuine p=7 fractional class unit: no abstract Dedekind or
unproved norm assumptions, only exact primitive principal ideal. -/
theorem actual_CM31_prime7_fractional_isUnit :
  IsUnit (((prime7over5:Ideal CMOrder31):CMFracIdeal)) := by
  apply isUnit_of_mul_isUnit_right
  rw [actual_CM31_prime2_prime7_fractional_product]
  exact actual_CM31_prime7_fractional_principal_unit

noncomputable def actualPrime7Class : ClassGroup CMOrder31 :=
  ClassGroup.mk CMFrac actual_CM31_prime7_fractional_isUnit.unit

/-- The actual prime above 7 represents precisely the inverse class
of the norm2 class-order-three generator: exact ClassGroup relation. -/
theorem actual_CM31_prime2_prime7_class_product_one :
  primeClass3 * actualPrime7Class = 1 := by
  unfold primeClass3 actualPrime7Class
  rw [←map_mul]
  have hI :
    (((fractional_prime_isUnit.unit *
       actual_CM31_prime7_fractional_isUnit.unit):CMFracIdealˣ):CMFracIdeal) =
       (((Ideal.span {cmOmega+2}):Ideal CMOrder31):CMFracIdeal) := by
     change (((primeTwoIdeal:Ideal CMOrder31):CMFracIdeal) *
       ((prime7over5:Ideal CMOrder31):CMFracIdeal)) = _
     exact actual_CM31_prime2_prime7_fractional_product
  apply (ClassGroup.mk_eq_one_of_coe_ideal hI).mpr
  exact ⟨cmOmega+2,cm_omega_plus_two_ne_zero,rfl⟩

/-- Full actual abstract class-group relation for Hecke-7 CM split prime.
The prime7 class is the positive SECOND power of peer's order3 class. -/
theorem actual_CM31_prime7_class_eq_order3_square :
  actualPrime7Class = primeClass3^2 := by
  have h := actual_CM31_prime2_prime7_class_product_one
  calc
   actualPrime7Class = primeClass3⁻¹ := eq_inv_of_mul_eq_one_right h
   _ = primeClass3^2 := by
      rw [←conjugateClass3_eq_inv]
      exact conjugateClass3_eq_square

#print axioms actual_CM31_prime7_fractional_isUnit
#print axioms actual_CM31_prime2_prime7_class_product_one
#print axioms actual_CM31_prime7_class_eq_order3_square
end GPT6HardTrace
