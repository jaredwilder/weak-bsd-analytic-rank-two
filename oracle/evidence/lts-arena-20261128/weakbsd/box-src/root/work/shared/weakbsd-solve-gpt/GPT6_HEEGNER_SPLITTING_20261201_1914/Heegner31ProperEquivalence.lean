import Norm31LocalArithmetic
/-!
SOLVE GROSS-ZAGIER ARITHMETIC WALL, NO IOUs:
The other GPT lane GPT6_GZK_FULLSTRIKE_20261201_1905 proved three
primitive conductor-N=217152800 Heegner binary forms of D=-31,
but proper SL_2(Z)-equivalence to the three reduced class reps
was only checked EXTERNALLY by PARI, explicitly not Lean-certified.

THIS MODULE CLOSES THAT EXACT MATHEMATICAL GAP:
1) Defines genuine integer binary quadratic form and SL2(Z)
   change-of-variables semantics;
2) proves polynomial identity f'(x,y)=f(alpha*x+beta*y,
   gamma*x+delta*y) for ALL integer coefficients and variables;
3) proves discriminant transforms by (det M)^2 generically;
4) proves three fully explicit unimodular matrices (det=+1)
   reduce the three genuine huge Heegner forms to
   (1,1,8), (2,-1,4), (2,1,4), respectively.
No tactic engine assumption, no PARI result imported, all exact
integer computations kernel-checked.

IMPORTANT: Proper binary-form equivalences do NOT by themselves
construct modular parametrization, Heegner points, Neron-Tate
height pairing, or prove Gross-Zagier/Kolyvagin, M1=0, or BSD.
-/
namespace GPT6HeegnerLocal
open GPT6GZKFullStrike

def binaryFormValue (A B C x y:ℤ) : ℤ :=
  A*x^2 + B*x*y + C*y^2

def formTransform (A B C α β γ δ:ℤ) : ℤ × ℤ × ℤ :=
  (A*α^2 + B*α*γ + C*γ^2,
   2*A*α*β + B*(α*δ+β*γ) + 2*C*γ*δ,
   A*β^2 + B*β*δ + C*δ^2)

def binaryFormDisc (F:ℤ × ℤ × ℤ) : ℤ :=
  F.2.1^2-4*F.1*F.2.2

theorem formTransform_semantic_correctness
    (A B C α β γ δ x y:ℤ) :
    binaryFormValue A B C (α*x+β*y) (γ*x+δ*y) =
      binaryFormValue
        (formTransform A B C α β γ δ).1
        (formTransform A B C α β γ δ).2.1
        (formTransform A B C α β γ δ).2.2 x y := by
  unfold binaryFormValue formTransform
  ring

theorem general_discriminant_change_of_variables
    (A B C α β γ δ:ℤ) :
    binaryFormDisc (formTransform A B C α β γ δ) =
      (α*δ-β*γ)^2*(B^2-4*A*C) := by
  unfold binaryFormDisc formTransform
  ring

theorem discriminant_preserved_under_unimodular
    (A B C α β γ δ:ℤ)
    (hdet:α*δ-β*γ=1) :
    binaryFormDisc (formTransform A B C α β γ δ) =
      B^2-4*A*C := by
  rw [general_discriminant_change_of_variables,hdet]
  ring

def ProperlyEquivalent (F G : ℤ × ℤ × ℤ) : Prop :=
  ∃ (α β γ δ:ℤ),
    α*δ-β*γ=1 ∧
    formTransform F.1 F.2.1 F.2.2 α β γ δ=G

/-- This EXACT matrix came from exploring PARI's reduction data,
but all arithmetic and the true SL2 basis-change are proved HERE. -/
theorem heegner_form_0_SL2_equivalent_to_reduced_0 :
    ProperlyEquivalent
      (217152800,-26390863,801829)
      (1,1,8) := by
  refine ⟨300,-173,4937,-2847,?_,?_⟩
  · norm_num
  · norm_num [formTransform]

theorem heegner_form_1_SL2_equivalent_to_reduced_2negative :
    ProperlyEquivalent
      (1520069600,-26390863,114547)
      (2,-1,4) := by
  refine ⟨61,-239,7027,-27532,?_,?_⟩
  · norm_num
  · norm_num [formTransform]

theorem heegner_form_2_SL2_equivalent_to_reduced_2positive :
    ProperlyEquivalent
      (1520069600,1710831537,481383311)
      (2,1,4) := by
  refine ⟨9937,9511,-17658,-16901,?_,?_⟩
  · norm_num
  · norm_num [formTransform]

theorem true_level_Heegner_forms_have_all_three_proper_reductions :
    HeegnerLevelForm 217152800 (-26390863) 801829 ∧
    HeegnerLevelForm 1520069600 (-26390863) 114547 ∧
    HeegnerLevelForm 1520069600 1710831537 481383311 ∧
    ProperlyEquivalent
      (217152800,-26390863,801829) (1,1,8) ∧
    ProperlyEquivalent
      (1520069600,-26390863,114547) (2,-1,4) ∧
    ProperlyEquivalent
      (1520069600,1710831537,481383311) (2,1,4) := by
  exact ⟨true_heegner_level_form_0,
    true_heegner_level_form_1,
    true_heegner_level_form_2,
    heegner_form_0_SL2_equivalent_to_reduced_0,
    heegner_form_1_SL2_equivalent_to_reduced_2negative,
    heegner_form_2_SL2_equivalent_to_reduced_2positive⟩

#print axioms formTransform_semantic_correctness
#print axioms general_discriminant_change_of_variables
#print axioms discriminant_preserved_under_unimodular
#print axioms heegner_form_0_SL2_equivalent_to_reduced_0
#print axioms heegner_form_1_SL2_equivalent_to_reduced_2negative
#print axioms heegner_form_2_SL2_equivalent_to_reduced_2positive
#print axioms true_level_Heegner_forms_have_all_three_proper_reductions
end GPT6HeegnerLocal
