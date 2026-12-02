import PrimeSquareNonprincipal
import Mathlib
/-!
Full abstract ClassGroup of the actual integral domain O_-31,
without assuming a Dedekind-domain structure: an explicit invertible
fractional ideal has class of EXACT order three.

The invertibility is not imported from missing ideal theory: proven
by explicit complementary integral ideal Q, PQ=(2), and the inverse
of the nonzero principal fractional ideal (2).
-/
namespace GPT6CMClass31
open GPT6GZKFullStrike
open scoped nonZeroDivisors
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

abbrev CMFrac := FractionRing CMOrder31
abbrev CMFracIdeal := FractionalIdeal (nonZeroDivisors CMOrder31) CMFrac

private theorem cmTwo_ne_zero : (2:CMOrder31) ≠ 0 := by
  intro h
  have hre := congrArg QuadraticAlgebra.re h
  norm_num [QuadraticAlgebra.re_ofNat,QuadraticAlgebra.re_zero] at hre

private theorem cmOmega_ne_zero : cmOmega ≠ 0 := by
  intro h
  have him := congrArg QuadraticAlgebra.im h
  norm_num [cmOmega,QuadraticAlgebra.im_zero] at him

/-- The nonzero principal (2) is a unit fractional ideal. -/
theorem two_fractional_ideal_isUnit :
  IsUnit (((Ideal.span {(2:CMOrder31)}):Ideal CMOrder31):CMFracIdeal) := by
  apply isUnit_iff_exists_inv.mpr
  refine ⟨(((Ideal.span {(2:CMOrder31)}):Ideal CMOrder31):CMFracIdeal)⁻¹, ?_⟩
  exact FractionalIdeal.coe_ideal_span_singleton_mul_inv CMFrac cmTwo_ne_zero

/-- Exact integral CM splitting PQ=(2), transported to fractional ideals. -/
theorem fractional_prime_factorization :
    ((primeTwoIdeal:Ideal CMOrder31):CMFracIdeal) *
      ((conjugatePrimeTwoIdeal:Ideal CMOrder31):CMFracIdeal) =
      (((Ideal.span {(2:CMOrder31)}):Ideal CMOrder31):CMFracIdeal) := by
  rw [← FractionalIdeal.coeIdeal_mul]
  exact congrArg (fun I:Ideal CMOrder31 => (I:CMFracIdeal)) prime_two_factorization

/-- The nonprincipal prime ideal of the -31 CM order is invertible
*without requiring* Dedekind instances or GZK. -/
theorem fractional_prime_isUnit :
    IsUnit (((primeTwoIdeal:Ideal CMOrder31):CMFracIdeal)) := by
  apply isUnit_of_mul_isUnit_left
  rw [fractional_prime_factorization]
  exact two_fractional_ideal_isUnit

noncomputable def primeClass3 : ClassGroup CMOrder31 :=
  ClassGroup.mk CMFrac fractional_prime_isUnit.unit

private theorem primeClass3_not_one : primeClass3 ≠ 1 := by
  intro h
  have hI : ((fractional_prime_isUnit.unit:CMFracIdeal)) =
    ((primeTwoIdeal:Ideal CMOrder31):CMFracIdeal) := rfl
  have hh := (ClassGroup.mk_eq_one_of_coe_ideal hI).mp h
  exact primeTwo_not_principal (by
    obtain ⟨x,_,hx⟩ := hh
    exact ⟨x,hx⟩)

private theorem primeClass3_cube_one : primeClass3^3 = 1 := by
  unfold primeClass3
  rw [← map_pow]
  have hI : (((fractional_prime_isUnit.unit)^3:CMFracIdealˣ):CMFracIdeal) =
    (((Ideal.span {cmOmega}):Ideal CMOrder31):CMFracIdeal) := by
    change (((primeTwoIdeal:Ideal CMOrder31):CMFracIdeal)^3) = _
    rw [← FractionalIdeal.coeIdeal_pow]
    rw [primeTwo_cube_is_principal]
  apply (ClassGroup.mk_eq_one_of_coe_ideal hI).mpr
  refine ⟨cmOmega,cmOmega_ne_zero,rfl⟩

/-- ACTUAL abstract class-group order exactly three, with no Dedekind
hypothesis. This is a genuine torsion member of the Picard/class group
of the real integral CM order, NOT merely a symbolic ideal equation. -/
theorem primeClass3_order_eq_three : orderOf primeClass3=3 :=
  orderOf_eq_prime primeClass3_cube_one primeClass3_not_one

#print axioms fractional_prime_factorization
#print axioms fractional_prime_isUnit
#print axioms primeClass3_not_one
#print axioms primeClass3_cube_one
#print axioms primeClass3_order_eq_three
end GPT6CMClass31
