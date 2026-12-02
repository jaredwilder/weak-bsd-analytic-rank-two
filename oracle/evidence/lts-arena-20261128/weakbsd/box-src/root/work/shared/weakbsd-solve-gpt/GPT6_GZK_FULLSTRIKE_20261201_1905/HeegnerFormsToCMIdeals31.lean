import CMNonprincipal31
import Heegner31ProperEquivalence
import Mathlib
/-!
EXACT LOCAL-TO-GLOBAL HEegner matching for actual E2605 at
N=217152800, D=-31, h=3.

Three huge primitive conductor-level integral CM quadratic forms,
one for EACH of the three proper SL2-equivalence classes, are verified
to use the SAME oriented local cyclic N-isogeny kernel
I_-=(N, omega-203957369). The ((B+1)/2) mod N congruence is
certified in Lean for all three actual forms. This directly connects
our ring-isomorphism/prime-class arithmetic to peer class forms.

Not a Gross--Zagier formula; no H1 or global BSD claimed.
-/
namespace GPT6GZKFullStrike
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

def heegnerA : Fin 3 → ℕ := ![217152800,1520069600,1520069600]
def heegnerB : Fin 3 → ℤ := ![-26390863,-26390863,1710831537]
def heegnerC : Fin 3 → ℕ := ![801829,114547,481383311]

theorem heegner_three_all_primitive_discriminant_minus31
    (i:Fin 3) :
    HeegnerLevelForm (heegnerA i) (heegnerB i) (heegnerC i) := by
  fin_cases i
  · exact true_heegner_level_form_0
  · exact true_heegner_level_form_1
  · exact true_heegner_level_form_2

theorem heegner_B_all_odd (i:Fin 3) :
    (heegnerB i + 1)%2=0 := by
  fin_cases i <;> norm_num [heegnerB]

theorem heegner_three_same_local_orientation (i:Fin 3) :
    ((heegnerB i+1)/2)% (E2605_Conductor:ℤ) = 203957369 := by
  fin_cases i <;> norm_num [heegnerB,E2605_Conductor]

theorem heegner_three_conductor_local_ideal_membership
    (i:Fin 3) :
    cmOmega-(((heegnerB i+1)/2:ℤ):CMOrder31)
      ∈ orientedMinusIdeal := by
  fin_cases i
  · change cmMinusHom (cmOmega-((-13195431:ℤ):CMOrder31))=0
    norm_num [cmMinusHom,cmEvalHom,cmEvalRoot,cmRootMinus,cmOmega,QuadraticAlgebra.re_ofNat,QuadraticAlgebra.im_ofNat]
    decide
  · change cmMinusHom (cmOmega-((-13195431:ℤ):CMOrder31))=0
    norm_num [cmMinusHom,cmEvalHom,cmEvalRoot,cmRootMinus,cmOmega,QuadraticAlgebra.re_ofNat,QuadraticAlgebra.im_ofNat]
    decide
  · change cmMinusHom (cmOmega-((855415769:ℤ):CMOrder31))=0
    norm_num [cmMinusHom,cmEvalHom,cmEvalRoot,cmRootMinus,cmOmega,QuadraticAlgebra.re_ofNat,QuadraticAlgebra.im_ofNat]
    decide

theorem heegner_three_forms_realize_all_three_proper_classes :
    GPT6HeegnerLocal.ProperlyEquivalent
      (217152800,-26390863,801829) (1,1,8) ∧
    GPT6HeegnerLocal.ProperlyEquivalent
      (1520069600,-26390863,114547) (2,-1,4) ∧
    GPT6HeegnerLocal.ProperlyEquivalent
      (1520069600,1710831537,481383311) (2,1,4) := by
  exact ⟨GPT6HeegnerLocal.heegner_form_0_SL2_equivalent_to_reduced_0,
    GPT6HeegnerLocal.heegner_form_1_SL2_equivalent_to_reduced_2negative,
    GPT6HeegnerLocal.heegner_form_2_SL2_equivalent_to_reduced_2positive⟩

#print axioms heegner_three_all_primitive_discriminant_minus31
#print axioms heegner_three_same_local_orientation
#print axioms heegner_three_conductor_local_ideal_membership
#print axioms heegner_three_forms_realize_all_three_proper_classes
end GPT6GZKFullStrike
