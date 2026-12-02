import HeegnerReduced31
import Mathlib
/-!
EXACT LOCAL ARITHMETIC ON ACTUAL E2605 HEegner K=Q(sqrt(-31)).
The conductor is N=32*5^2*521^2. The fundamental-discriminant
arithmetic is D=-31, D=1 mod8 and 31 prime; explicit square roots
of D at both odd bad primes 5 and 521 are 2 and 129.

The original sibling already produced three primitive level-N
quadratic-form embeddings. Our new proof isolates the exact
local Heegner splitting witnesses, and a single global B root
modulo 4N, for direct use by a Gross-Zagier formalizer.

This DOES NOT prove a Heegner point height formula or M1=0.
-/
namespace GPT6HeegnerLocal
open GPT6GZKFullStrike

theorem E2605_conductor_factors :
    E2605_Conductor = 32 * 5^2 * 521^2 := by
  norm_num [E2605_Conductor]

theorem D31_fundamental_discriminant_arithmetic :
    Nat.Prime 31 ∧ ((-31:ℤ) % 4 = 1) ∧ ((-31:ℤ) % 8 = 1) := by
  norm_num

theorem split_at_five_explicit :
    ∃ (x:ZMod 5), x^2 = (-31:ZMod 5) := by
  refine ⟨2,?_⟩
  decide

theorem split_at_five_two_roots :
    (2:ZMod 5)^2 = (-31:ZMod 5) ∧
    (3:ZMod 5)^2 = (-31:ZMod 5) := by
  constructor <;> decide

theorem split_at_521_explicit :
    ∃ (x:ZMod 521), x^2 = (-31:ZMod 521) := by
  refine ⟨129,?_⟩
  decide

theorem split_at_521_two_roots :
    (129:ZMod 521)^2 = (-31:ZMod 521) ∧
    (392:ZMod 521)^2 = (-31:ZMod 521) := by
  constructor <;> decide

/-- B is a genuine square root of D modulo 4N for the
actual E2605 conductor. This supplies an exact Heegner
embedding congruence, not an approximate root. -/
theorem heegner_discriminant_root_mod_fourN :
    ((-26390863:ℤ)^2 + 31) %
        (4 * (E2605_Conductor:ℤ)) = 0 := by
  norm_num [E2605_Conductor]

/-- The arithmetic is simultaneously compatible with the
existing true primitive three level-N form witnesses. -/
theorem three_level_embeddings_with_local_splitting :
    (∃ (x:ZMod 5), x^2 = (-31:ZMod 5)) ∧
    (∃ (y:ZMod 521), y^2 = (-31:ZMod 521)) ∧
    HeegnerLevelForm 217152800 (-26390863) 801829 ∧
    HeegnerLevelForm 1520069600 (-26390863) 114547 ∧
    HeegnerLevelForm 1520069600 1710831537 481383311 := by
  exact ⟨split_at_five_explicit,
    split_at_521_explicit,
    true_heegner_level_form_0,
    true_heegner_level_form_1,
    true_heegner_level_form_2⟩

#print axioms E2605_conductor_factors
#print axioms D31_fundamental_discriminant_arithmetic
#print axioms split_at_five_two_roots
#print axioms split_at_521_two_roots
#print axioms heegner_discriminant_root_mod_fourN
#print axioms three_level_embeddings_with_local_splitting
end GPT6HeegnerLocal
