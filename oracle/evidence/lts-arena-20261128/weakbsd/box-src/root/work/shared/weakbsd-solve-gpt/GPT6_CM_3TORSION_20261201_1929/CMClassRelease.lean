import PeerCMFusion
import ReducedFormsIdealOrbit
import Mathlib
/-!
PRODUCTION RELEASE — exact order-three class-group object for CM
quadratic integer algebra Z[ω] with ω²−ω+8=0, discriminant -31.

This is constructed using REAL ideals, an independently verified
mod-2 CRT, a genuinely nonprincipal prime, exact principal cube,
explicit principal-ideal cancellation and fractional invertibility.
Verified equality to GPT's independent ideal-generator model.

This is a NEW algebraic prerequisite for CM Heegner methods.
It does NOT prove Heegner height zero, GZK, E2605 weak BSD, or the
unrestricted Birch-Swinnerton-Dyer conjecture.
-/
namespace GPT6CMClass31
open GPT6GZKFullStrike

/-- Actual class of order exactly three, mutually validated against
both GPT CM arithmetic constructions; the -31 quadratic order modulo 2
is *exactly* a product of the two residue fields. -/
theorem CM31_integrated_class_three_theorem :
  orderOf primeClass3 = 3 ∧
  primeTwoIdeal.IsMaximal ∧
  conjugatePrimeTwoIdeal.IsMaximal ∧
  primeTwoIdeal * conjugatePrimeTwoIdeal = Ideal.span {(2:CMOrder31)} ∧
  primeTwoIdeal ^ 3 = Ideal.span {cmOmega} ∧
  (¬ ∃ x:CMOrder31, primeTwoIdeal = Ideal.span {x}) ∧
  (¬ ∃ x:CMOrder31, primeTwoIdeal ^ 2 = Ideal.span {x}) ∧
  GPT6GZKFullStrike.cmPrimeTwo = primeTwoIdeal ∧
  Nonempty ((CMOrder31 ⧸ Ideal.span {(2:CMOrder31)}) ≃+* (ZMod 2 × ZMod 2)) ∧
  conjugateClass3 = primeClass3^2 ∧
  Nat.card (Subgroup.zpowers primeClass3) = 3 ∧
  Nonempty (Fin 3 ≃ Subgroup.zpowers primeClass3) ∧
  idealFromForm 1 1 = ⊤ ∧
  idealFromForm 2 (-1) = primeTwoIdeal ∧
  idealFromForm 2 1 = conjugatePrimeTwoIdeal := by
  exact ⟨primeClass3_order_eq_three,
    primeTwo_maximal,conjugatePrimeTwo_maximal,
    prime_two_factorization,primeTwo_cube_is_principal,
    primeTwo_not_principal,primeTwo_square_not_principal,
    peer_generator_ideal_eq_our_kernel_prime,⟨splitModTwo⟩,
    conjugateClass3_eq_square,primeClass3_cyclic_subgroup_card,
    ⟨primeClass3_three_orbit_equiv⟩,
    reducedForm_118_unit_class,
    reducedForm_2neg14_exact_ideal.trans reducedFormPrimeIdeal_matches_P,
    reducedForm_214_exact_ideal.trans reducedFormConjugateIdeal_matches_Q⟩

#print axioms primeTwo_cube_is_principal
#print axioms primeTwo_not_principal
#print axioms prime_two_factorization
#print axioms splitModTwo
#print axioms cmNorm_eq_zero_iff_zero
#print axioms primeTwo_square_not_principal
#print axioms peer_generator_ideal_eq_our_kernel_prime
#print axioms fractional_prime_isUnit
#print axioms primeClass3_order_eq_three
#print axioms conjugateClass3_eq_square
#print axioms primeClass3_cyclic_subgroup_card
#print axioms primeClass3_three_orbit_equiv
#print axioms reducedCM31_form_ideal_dictionary
#print axioms CM31_integrated_class_three_theorem
end GPT6CMClass31
