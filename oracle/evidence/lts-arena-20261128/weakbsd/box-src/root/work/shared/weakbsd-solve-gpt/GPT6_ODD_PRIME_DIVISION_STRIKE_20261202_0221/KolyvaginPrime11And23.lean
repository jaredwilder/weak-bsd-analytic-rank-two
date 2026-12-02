import E2605TrueOddKummer
import E2605FourSupport
import Mathlib
/-!
This identifies TWO bona fide arithmetic Kolyvagin auxiliary primes
for the p=3 E2605 rank-three descent, NOT the unrelated Hecke7/19:

 ℓ=11,23: ℓ good for E2605, ℓ inert in K=Q(sqrt(-31)),
 3|(ℓ+1), and E2605 a_ℓ=0.

These are all exact original curve / CM field statements, not qseries
surrogates. They do NOT automatically supply global reciprocity,
Heegner Euler-system seed or local Selmer control, which remain open.
-/
namespace GPT6OddPrimeDivision
open FearlessSquarefreeAnalytic
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

/-- The arithmetic prime conditions for the actual E2605 curve, p=3,
discriminant -31 (Heegner quadratic field), excluding bad reduction at
2,5,521. -/
def isTrueKolyvagin3Candidate (ℓ:ℕ) : Prop :=
    Nat.Prime ℓ ∧ ¬ℓ∣(2*5*521:ℕ) ∧
    3∣ℓ+1 ∧ jacobiSym (-31:ℤ) ℓ = -1 ∧
    (W 2605).LFunction ℓ = 0

private theorem h11_inert : jacobiSym (-31:ℤ) 11 = -1 := by
  decide +kernel

private theorem h23_inert : jacobiSym (-31:ℤ) 23 = -1 := by
  decide +kernel

/-- Actual ℓ11 fits all arithmetic selection constraints. -/
theorem actual_Kolyvagin_auxiliary_prime11 :
  isTrueKolyvagin3Candidate 11 := by
  refine ⟨by norm_num,by norm_num,by norm_num,h11_inert,?_⟩
  exact GPT6CM.E2605_LFunction_support_one_mod_four 11
       (by norm_num) (by norm_num)

/-- Actual ℓ23 fits all arithmetic selection constraints. -/
theorem actual_Kolyvagin_auxiliary_prime23 :
  isTrueKolyvagin3Candidate 23 := by
  refine ⟨by norm_num,by norm_num,by norm_num,h23_inert,?_⟩
  exact GPT6CM.E2605_LFunction_support_one_mod_four 23
       (by norm_num) (by norm_num)

/-- There are TWO separate and compatible selection primes, allowing
the actual two-prime Euler-system arithmetic approach to be attempted,
with **none of the global seed/local Tate duality assumptions hidden**. -/
theorem actual_two_distinct_Kolyvagin_auxiliary_primes :
   isTrueKolyvagin3Candidate 11 ∧
   isTrueKolyvagin3Candidate 23 ∧
   11 ≠ (23:ℕ) := by
  exact ⟨actual_Kolyvagin_auxiliary_prime11,
    actual_Kolyvagin_auxiliary_prime23,by norm_num⟩

#print axioms actual_Kolyvagin_auxiliary_prime11
#print axioms actual_Kolyvagin_auxiliary_prime23
#print axioms actual_two_distinct_Kolyvagin_auxiliary_primes
end GPT6OddPrimeDivision
