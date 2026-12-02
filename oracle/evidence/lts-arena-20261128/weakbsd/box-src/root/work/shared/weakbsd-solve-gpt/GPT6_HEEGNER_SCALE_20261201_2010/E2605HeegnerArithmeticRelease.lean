import LevelHeegnerLocalOrientation
import Mathlib
/-!
PRODUCTION kernel release for actual E2605 Heegner problem.

This closes the exact conductor-N ideal-form / class-group gap:
 - actual 3 huge Heegner lattice ideals and unimodular bases;
 - three small explicit CM conjugate scaling elements;
 - proven classes 1,[P]^2,[P] of exact 3-order;
 - explicit generator for first huge ideal and rigorous
   nonprincipality of the other two;
 - +orientation all three at N=217152800, conjugation sends them
   to the complementary -orientation;
 - all corresponding primitive Heegner quadratic forms reduce by
   actual SL2 Z matrices (peer proof).

Analytic H1(E2605)=0, height-zero Gross-Zagier and any case or
universal weak BSD theorem are NOT claimed and remain unproved.
-/
namespace GPT6CMHeegnerScale
open GPT6GZKFullStrike GPT6CMClass31
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem actual_p_not_one : primeClass3≠1 := by
  intro h
  have hh := primeClass3_order_eq_three
  simp [h] at hh

private theorem actual_p_square_not_one : primeClass3^2≠1 :=
  pow_ne_one_of_lt_orderOf (by norm_num) (by
    rw [primeClass3_order_eq_three]
    norm_num)

private theorem actual_p_square_not_p : primeClass3^2≠primeClass3 := by
  intro heq
  have he : primeClass3^2=primeClass3^1 := by simpa using heq
  have hh : (2:ℕ)=1 := (pow_injOn_Iio_orderOf
    (by simp [primeClass3_order_eq_three] : 2 ∈ Set.Iio (orderOf primeClass3))
    (by simp [primeClass3_order_eq_three] : 1 ∈ Set.Iio (orderOf primeClass3))) he
  omega

/-- The actual THREE level-N HEegner ideals are distinct elements
of the *true Mathlib ClassGroup* (not merely distinct binary form
labels or distinct ideal lattices). -/
theorem actual_three_heegner_level_classes_pairwise_distinct :
  levelClass0 ≠ levelClass1 ∧
  levelClass0 ≠ levelClass2 ∧
  levelClass1 ≠ levelClass2 := by
  rw [levelClass0_eq_one,levelClass1_eq_conjugate,
    levelClass2_eq_prime,conjugateClass3_eq_square]
  exact ⟨Ne.symm actual_p_square_not_one,
    Ne.symm actual_p_not_one,
    actual_p_square_not_p⟩

/-- Fully integrated arithmetic PREPARATION to Gross--Zagier on E2605:
all true conductor Heegner forms have certified ideal-class
representatives, distinct order-three classes, plus orientation,
Galois conjugate lands in minus orientation. This is NOT a height
identity, an analytic rank statement, or weak BSD. -/
theorem full_actual_E2605_conductor_heegner_arithmetic_bridge :
   levelIdeal0 = Ideal.span {(⟨-7784,4937⟩:O)} ∧
   (¬ ∃ x:O,levelIdeal1=Ideal.span {x}) ∧
   (¬ ∃ x:O,levelIdeal2=Ideal.span {x}) ∧
   levelClass0=1 ∧
   levelClass1=primeClass3^2 ∧
   levelClass2=primeClass3 ∧
   orderOf primeClass3=3 ∧
   (levelClass0≠levelClass1 ∧ levelClass0≠levelClass2 ∧
    levelClass1≠levelClass2) ∧
   (∀ i:Fin 3, ∀z:O,
      z∈![levelIdeal0,levelIdeal1,levelIdeal2] i →
        cmConjugate z∈orientedMinusIdeal) ∧
   GPT6HeegnerLocal.ProperlyEquivalent
      (217152800,-26390863,801829) (1,1,8) ∧
   GPT6HeegnerLocal.ProperlyEquivalent
      (1520069600,-26390863,114547) (2,-1,4) ∧
   GPT6HeegnerLocal.ProperlyEquivalent
      (1520069600,1710831537,481383311) (2,1,4) := by
  exact ⟨levelIdeal0_explicit_principal_generator,
    levelIdeal1_not_principal,
    levelIdeal2_not_principal,
    levelClass0_eq_one,
    levelClass1_eq_conjugate.trans conjugateClass3_eq_square,
    levelClass2_eq_prime,
    primeClass3_order_eq_three,
    actual_three_heegner_level_classes_pairwise_distinct,
    all_three_conjugate_into_minus,
    GPT6HeegnerLocal.heegner_form_0_SL2_equivalent_to_reduced_0,
    GPT6HeegnerLocal.heegner_form_1_SL2_equivalent_to_reduced_2negative,
    GPT6HeegnerLocal.heegner_form_2_SL2_equivalent_to_reduced_2positive⟩

#print axioms actual_three_heegner_level_classes_pairwise_distinct
#print axioms full_actual_E2605_conductor_heegner_arithmetic_bridge
end GPT6CMHeegnerScale
