import ReducedClassAll
import Heegner31ProperEquivalence
/-!
EXHAUSTIVE true arithmetic bridge:
EVERY reduced integer positive definite binary form of D=-31
(with standard reduced-boundary orientation) is properly SL2(Z)-
equivalent to ONE OF THREE ACTUAL LEVEL N=217152800 E2605
HEEGNER FORMS. This combines our new all-reduced-triples
CLASSIFICATION with independent GPT's actual 3 explicit determinant
+1 huge conductor form transformations.

This is not a class-group completeness theorem unless the classical
reduction theorem and ideal-class correspondence are ALSO formalized.
No claim of a Heegner height or Gross-Zagier identity.
-/
namespace GPT6CM31AllReduced
open GPT6HeegnerLocal
set_option maxHeartbeats 100000000

theorem every_reduced_minus31_form_reached_by_actual_E2605_Heegner :
    ∀ a b c:ℤ, ReducedMinus31 a b c →
      ProperlyEquivalent (217152800,-26390863,801829) (a,b,c) ∨
      ProperlyEquivalent (1520069600,-26390863,114547) (a,b,c) ∨
      ProperlyEquivalent (1520069600,1710831537,481383311) (a,b,c) := by
  intro a b c h
  rcases reduced_minus31_has_only_three_triples a b c h with
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact Or.inl heegner_form_0_SL2_equivalent_to_reduced_0
  · exact Or.inr (Or.inl heegner_form_1_SL2_equivalent_to_reduced_2negative)
  · exact Or.inr (Or.inr heegner_form_2_SL2_equivalent_to_reduced_2positive)

#print axioms every_reduced_minus31_form_reached_by_actual_E2605_Heegner
end GPT6CM31AllReduced
