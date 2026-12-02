import LocalOrientation71
import Mathlib
/-!
PRODUCTION kernel release for new field Q(sqrt(-71)): verified all
7 genuine E2605 conductor-level Heegner forms, 7 proper SL₂ reductions,
full finite proof that -71 has exactly 7 reduced forms, same local
cyclic-N ring-hom kernel, and 2,5,521 split arithmetic. Class number
=7 is an external standard Gauss theorem consequence, NOT claimed
as already formalized here. This removes a p3 class-number-divisibility
obstruction IF the full Gauss ideal-class bijection is formalized.

Gross–Zagier, Kolyvagin, Shimura reciprocity, the 2605 Mellin H1=0,
and unrestricted BSD all remain open.
-/
namespace GPT6AlternateCM71
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

/-- The actual E2605 conductor N=32*5²*521², fundamental D=-71,
proper pairwise distinct reduced class-form labels, their full explicit
7 conductor-level witnesses and common CM local orientation. -/
theorem full_alternate_CM71_actual_E2605_Heegner_arithmetic_package :
  N71=(32:ℤ)*5^2*521^2 ∧
  ((-71:ℤ)%8=1) ∧
  jacobiSym (-71:ℤ) 5=1 ∧
  jacobiSym (-71:ℤ) 521=1 ∧
  trueReduced71.card=7 ∧
  Nat.Coprime 3 trueReduced71.card ∧
  (∀ a b c:ℤ, Reduced71 a b c → ((a,b),c)∈expectedReduced71) ∧
  (∀ i:Fin 7,
     ProperlyEquivalent71
       (heegnerA71 i) (heegnerB71 i) (heegnerC71 i)
       (reducedA71 i) (reducedB71 i) (reducedC71 i)) ∧
  (∀ i:Fin 7,
     genuineHeegnerIdeal71 i ≤ conductorOrientation71) ∧
  (Finset.univ.image (fun i:Fin 7 =>
    ((reducedA71 i,reducedB71 i),reducedC71 i)) = expectedReduced71) := by
  have hsplit := true_CM71_Heegner_prime_splitting
  refine ⟨by norm_num [N71],hsplit.1,hsplit.2.1,hsplit.2.2,
     true_reduced_minus71_exact_count,?_,
     all_reduced_discriminant_minus71_are_in_seven,
     actual_seven_level_Heegner71_properly_equivalent,
     all_seven_CM71_ideals_use_same_oriented_cyclic_N,
     actual_seven_level_Heegner71_cover_all_reduced_forms⟩
  rw [true_reduced_minus71_exact_count]
  norm_num

#print axioms full_alternate_CM71_actual_E2605_Heegner_arithmetic_package
end GPT6AlternateCM71
