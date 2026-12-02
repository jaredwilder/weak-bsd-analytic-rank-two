import FractionalClass3
import Mathlib
/-!
Full three-element CM ideal-class orbit, explicit actual classes
of the unit ideal O, the nonprincipal prime P=(2,ω), and its conjugate
Q=(2,1−ω). Independent Heegner level-N forms are reduced to exactly
those three norm classes by sibling; this theorem proves algebraic
distinctness / inversion in the abstract Mathlib class group itself.
-/
namespace GPT6CMClass31
open GPT6GZKFullStrike
open scoped nonZeroDivisors
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

/-- Conjugate ideal Q is an invertible fractional ideal. -/
theorem fractional_conjugate_prime_isUnit :
  IsUnit (((conjugatePrimeTwoIdeal:Ideal CMOrder31):CMFracIdeal)) := by
  apply isUnit_of_mul_isUnit_right
  rw [fractional_prime_factorization]
  exact two_fractional_ideal_isUnit

noncomputable def conjugateClass3 : ClassGroup CMOrder31 :=
  ClassGroup.mk CMFrac fractional_conjugate_prime_isUnit.unit

/-- Conjugate ideal classes multiply to the unit, because P·Q=(2). -/
theorem prime_conjugate_classes_product_one :
  primeClass3 * conjugateClass3 = 1 := by
  unfold primeClass3 conjugateClass3
  rw [← map_mul]
  have hI :
    (((fractional_prime_isUnit.unit * fractional_conjugate_prime_isUnit.unit)
      :CMFracIdealˣ):CMFracIdeal) =
       (((Ideal.span {(2:CMOrder31)}):Ideal CMOrder31):CMFracIdeal) := by
    change (((primeTwoIdeal:Ideal CMOrder31):CMFracIdeal) *
      ((conjugatePrimeTwoIdeal:Ideal CMOrder31):CMFracIdeal)) = _
    exact fractional_prime_factorization
  apply (ClassGroup.mk_eq_one_of_coe_ideal hI).mpr
  have h2 : (2:CMOrder31) ≠ 0 := by
    intro hx
    have hre := congrArg QuadraticAlgebra.re hx
    norm_num [QuadraticAlgebra.re_ofNat,QuadraticAlgebra.re_zero] at hre
  exact ⟨(2:CMOrder31),h2,rfl⟩

/-- Conjugate prime Q represents the INVERSE of our class P. -/
theorem conjugateClass3_eq_inv : conjugateClass3 = primeClass3⁻¹ := by
  have h := prime_conjugate_classes_product_one
  exact eq_inv_of_mul_eq_one_right h

/-- Because P has order exactly 3, Q is the SECOND positive power P². -/
theorem conjugateClass3_eq_square : conjugateClass3 = primeClass3^2 := by
  rw [conjugateClass3_eq_inv]
  have h3 : primeClass3^3 = 1 := by
    rw [← orderOf_dvd_iff_pow_eq_one, primeClass3_order_eq_three]
  symm
  apply eq_inv_of_mul_eq_one_left
  calc
    primeClass3^2 * primeClass3 = primeClass3^3 := (pow_succ _ _).symm
    _ = 1 := h3

/-- This actual class group contains a cyclic subgroup of exactly 3
true distinct classes, independently of any class-number finiteness. -/
theorem primeClass3_cyclic_subgroup_card :
  Nat.card (Subgroup.zpowers primeClass3) = 3 := by
  rw [Nat.card_zpowers]
  exact primeClass3_order_eq_three

/-- The concrete three-element orbit is canonically equivalent to Fin 3,
with index 0=the unit class, index 1=P, index 2=Q.
The bijection is NOT an assumed abstract class-number=3 claim. -/
noncomputable def primeClass3_three_orbit_equiv :
    Fin 3 ≃ Subgroup.zpowers primeClass3 := by
  have h3 : primeClass3^3 = 1 := by
    rw [← orderOf_dvd_iff_pow_eq_one,primeClass3_order_eq_three]
  have hf : IsOfFinOrder primeClass3 :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨3,by norm_num,h3⟩
  simpa only [primeClass3_order_eq_three] using
    (finEquivZPowers hf)

#print axioms fractional_conjugate_prime_isUnit
#print axioms prime_conjugate_classes_product_one
#print axioms conjugateClass3_eq_square
#print axioms primeClass3_cyclic_subgroup_card
#print axioms primeClass3_three_orbit_equiv
end GPT6CMClass31
