import ReducedInequiv31
import AllFormsActualHeegner
/-!
EXACT THREE (NOT merely at most three) proper SL2(Z)-EQUIVALENCE
CLASSES of ALL POSITIVE DEFINITE INTEGER binary quadratic forms
of fundamental discriminant -31.

The three EXACT conductor N=217152800 Heegner forms independently
certified by peers are:
 H0 = (217152800,-26390863,801829)
 H1 = (1520069600,-26390863,114547)
 H2 = (1520069600,1710831537,481383311)

1. Every form with a>0, b²-4ac=-31 is properly equivalent to
   at least ONE of H0,H1,H2. This was proved by well-founded
   constructive Gauss reduction and exhaustive three reduced forms.
2. H0,H1,H2 are pairwise PROPERLY INEQUIVALENT: proved from exact
   integer quadratic Diophantine obstructions, using unimodular
   equivalence symmetry and transitivity, no appeal to class group.

Thus the FULL PROPER BINARY QUADRATIC FORM class number for D=-31
is EXACTLY three, in the precise equivalence relation defined by
GPT6HeegnerLocal.ProperlyEquivalent. This is NOT a proof of
Nat.card (Mathlib ClassGroup O)=3 without a separate ideal/form
bijection theorem. No GZK/Heegner heights/L derivative/BSD.
-/
namespace GPT6CM31GaussDescent
open GPT6HeegnerLocal
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem proper_inequivalence_transport
    (H0 H1 R0 R1:ℤ×ℤ×ℤ)
    (hR:¬ProperlyEquivalent R0 R1)
    (h0:ProperlyEquivalent H0 R0)
    (h1:ProperlyEquivalent H1 R1) :
    ¬ProperlyEquivalent H0 H1 := by
  intro hH
  have hEq : ProperlyEquivalent R0 R1 :=
    properlyEquivalent_transitive R0 H0 R1
      (properlyEquivalent_symmetric H0 R0 h0)
      (properlyEquivalent_transitive H0 H1 R1 hH h1)
  exact hR hEq

theorem actual_three_E2605_conductor_Heegner_forms_pairwise_inequivalent :
    (¬ProperlyEquivalent
      (217152800,-26390863,801829)
      (1520069600,-26390863,114547)) ∧
    (¬ProperlyEquivalent
      (217152800,-26390863,801829)
      (1520069600,1710831537,481383311)) ∧
    (¬ProperlyEquivalent
      (1520069600,-26390863,114547)
      (1520069600,1710831537,481383311)) := by
  rcases three_reduced_minus31_classes_pairwise_inequivalent
    with ⟨h01,h02,h12⟩
  exact ⟨
    proper_inequivalence_transport
      (217152800,-26390863,801829)
      (1520069600,-26390863,114547)
      (1,1,8) (2,-1,4)
      h01
      heegner_form_0_SL2_equivalent_to_reduced_0
      heegner_form_1_SL2_equivalent_to_reduced_2negative,
    proper_inequivalence_transport
      (217152800,-26390863,801829)
      (1520069600,1710831537,481383311)
      (1,1,8) (2,1,4)
      h02
      heegner_form_0_SL2_equivalent_to_reduced_0
      heegner_form_2_SL2_equivalent_to_reduced_2positive,
    proper_inequivalence_transport
      (1520069600,-26390863,114547)
      (1520069600,1710831537,481383311)
      (2,-1,4) (2,1,4)
      h12
      heegner_form_1_SL2_equivalent_to_reduced_2negative
      heegner_form_2_SL2_equivalent_to_reduced_2positive⟩

theorem exact_three_classes_all_positive_D_minus31_forms :
    (∀ a b c:ℤ,0<a → b^2-4*a*c=-31 →
      ProperlyEquivalent (a,b,c)
        (217152800,-26390863,801829) ∨
      ProperlyEquivalent (a,b,c)
        (1520069600,-26390863,114547) ∨
      ProperlyEquivalent (a,b,c)
        (1520069600,1710831537,481383311)) ∧
    (¬ProperlyEquivalent
        (217152800,-26390863,801829)
        (1520069600,-26390863,114547)) ∧
    (¬ProperlyEquivalent
        (217152800,-26390863,801829)
        (1520069600,1710831537,481383311)) ∧
    (¬ProperlyEquivalent
        (1520069600,-26390863,114547)
        (1520069600,1710831537,481383311)) := by
  rcases actual_three_E2605_conductor_Heegner_forms_pairwise_inequivalent
    with ⟨h01,h02,h12⟩
  exact ⟨every_positive_D31_form_equiv_to_actual_conductor_Heegner,
    h01,h02,h12⟩

#print axioms proper_inequivalence_transport
#print axioms actual_three_E2605_conductor_Heegner_forms_pairwise_inequivalent
#print axioms exact_three_classes_all_positive_D_minus31_forms
end GPT6CM31GaussDescent
