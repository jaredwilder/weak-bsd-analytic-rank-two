import ActualLocalQuadraticFactor
import GenericThreeCompatibleInertEuler
import Mathlib
/-!
Direct actual good prime11 Euler denominator for ORIGINAL E2605 and
its genuine quadratic twist E80755. Prove actual a_11=0, inert
-31-character = -1, all actual Z[X] Euler factors multiply to
1+22X²+121X⁴, the genuine Frobenius-squared local prediction.
This is arithmetic identity from actual rational elliptic LFunction,
not yet identified with the local number-field Hasse-Weil reduction.
-/
namespace GPT6CM31TrueF121
open GPT6CM31TrueLocalEuler GPT6OddPrimeDivision
open Polynomial
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

/-- Actual original E2605 rational local trace at prime11 is 0. -/
theorem true_original_E2605_coefficient_11_zero : a2605 11=0 := by
  have h : (((FearlessSquarefreeAnalytic.W 2605).LFunction 11):ℂ)=0 := by
    simpa using true_E2605_inert_odd_prime_power 11 0 (by decide) (by decide)
  exact_mod_cast h

/-- The actual quadratic character of K31 at11 is -1 (inert). -/
theorem true_character_31_inert_at_11 : chi31 11=-1 := by
  decide +kernel

/-- Original E80755 twist is ALSO trace0 at11. -/
theorem true_aux80755_coefficient_11_zero : a80755 11=0 := by
  rw [true_E80755_local_prime_trace_twist,true_character_31_inert_at_11,
      true_original_E2605_coefficient_11_zero]
  ring

/-- Exact inert local polynomial for ACTUAL elliptic Hasse-Weil
coefficients, not generic formal variables. -/
theorem true_E2605_E80755_prime_11_inert_Euler :
  quadraticEuler (a2605 11) 11 * quadraticEuler (a80755 11) 11 =
    1 + C (22:ℤ)*X^2 + C (121:ℤ)*X^4 := by
  rw [true_E2605_E80755_inert_quadratic_Euler 11 true_character_31_inert_at_11]
  simp [inertEuler,inertFrobSquareTrace,true_original_E2605_coefficient_11_zero]

#print axioms true_original_E2605_coefficient_11_zero
#print axioms true_character_31_inert_at_11
#print axioms true_aux80755_coefficient_11_zero
#print axioms true_E2605_E80755_prime_11_inert_Euler
end GPT6CM31TrueF121
