import TrueGaussDescent31
/-!
FINISHED INDEPENDENT UNCONDITIONAL GLOBAL QUADRATIC FORM
CLASSIFICATION FOR DISCRIMINANT -31.

EVERY positive definite integer binary quadratic form (a,b,c) with
a>0 and b²-4ac=-31 is PROPERLY equivalent via an explicit
determinant+1 SL2(Z) integer matrix to exactly one among the
three Gauss-reduced representatives as an OR proposition:
 (1,1,8), (2,-1,4), (2,1,4).

We do not claim pairwise non-equivalence here: that requires the
standard uniqueness of reduced equivalence classes.
This is all forms, not merely originally reduced forms.
Does NOT establish all actual ideal CLASSGROUP class number 3
without a separate ideal/form correspondence theorem.
-/
namespace GPT6CM31GaussDescent
open GPT6HeegnerLocal GPT6CM31AllReduced

theorem every_positive_form_minus31_equiv_to_one_of_three
    (a b c:ℤ) (ha:0<a) (hDisc:b^2-4*a*c=-31) :
    ProperlyEquivalent (a,b,c) (1,1,8) ∨
    ProperlyEquivalent (a,b,c) (2,-1,4) ∨
    ProperlyEquivalent (a,b,c) (2,1,4) := by
  obtain ⟨A,B,C,hred,hEq⟩ :=
    any_discriminant_minus31_form_reduces a b c ha hDisc
  rcases reduced_minus31_has_only_three_triples A B C hred with
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact Or.inl hEq
  · exact Or.inr (Or.inl hEq)
  · exact Or.inr (Or.inr hEq)

#print axioms every_positive_form_minus31_equiv_to_one_of_three
end GPT6CM31GaussDescent
