import FormActionSymm
import FullGaussClass31
/-!
FULL CONDUCTOR HEegner UNIVERSAL INTEGRAL FORM BRIDGE AT D=-31.
For EVERY positive definite INTEGER quadratic form ax²+bxy+cy²
of discriminant -31 (not just reduced / primitive-representative
finite cases), formally prove that it is SL2(Z)-properly equivalent
to one of THREE EXACT E2605 level N=217152800 Heegner forms.

Proof composition:
  constructive Gauss reduction by strict integer descent
  + exhaustive three reduced triples
  + genuine all-integer determinant-one action INVERSE/transitivity
  + peer independently checked huge true conductor-level
    SL2-equivalence matrices.
No modularity/GZK/analytic rank assumption.
This still does not prove *all ideal classes* correspond to these
forms; that needs separate ideal-form class equivalence.
-/
namespace GPT6CM31GaussDescent
open GPT6HeegnerLocal GPT6CM31AllReduced

theorem every_positive_D31_form_equiv_to_actual_conductor_Heegner
    (a b c:ℤ) (ha:0<a) (hDisc:b^2-4*a*c=-31) :
    ProperlyEquivalent (a,b,c) (217152800,-26390863,801829) ∨
    ProperlyEquivalent (a,b,c) (1520069600,-26390863,114547) ∨
    ProperlyEquivalent (a,b,c) (1520069600,1710831537,481383311) := by
  rcases every_positive_form_minus31_equiv_to_one_of_three a b c ha hDisc with
    h0|h1|h2
  · exact Or.inl
      (properlyEquivalent_transitive (a,b,c) (1,1,8)
        (217152800,-26390863,801829) h0
          (properlyEquivalent_symmetric
            (217152800,-26390863,801829) (1,1,8)
            heegner_form_0_SL2_equivalent_to_reduced_0))
  · exact Or.inr (Or.inl
      (properlyEquivalent_transitive (a,b,c) (2,-1,4)
        (1520069600,-26390863,114547) h1
          (properlyEquivalent_symmetric
            (1520069600,-26390863,114547) (2,-1,4)
            heegner_form_1_SL2_equivalent_to_reduced_2negative)))
  · exact Or.inr (Or.inr
      (properlyEquivalent_transitive (a,b,c) (2,1,4)
        (1520069600,1710831537,481383311) h2
          (properlyEquivalent_symmetric
            (1520069600,1710831537,481383311) (2,1,4)
            heegner_form_2_SL2_equivalent_to_reduced_2positive)))

#print axioms every_positive_D31_form_equiv_to_actual_conductor_Heegner
end GPT6CM31GaussDescent
