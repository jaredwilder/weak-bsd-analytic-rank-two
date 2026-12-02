import AllFormsActualHeegner
import E2605SingleRealMomentWall
import FearlessUniversalCloseV3
/-!
EXPERIMENTAL ACTUAL FULL BSD PROOF ATTEMPT, NOT A THEOREM RELEASE.
Genuine all-positive-definite CM D=-31 Gauss form reduction and
all 3 exact conductor-N Heegner representatives are now kernel proven.

Attempt exact E2605 original WeakBSD and unrestricted formal target.
What is STILL MISSING is an actual modular-parametrized Heegner point
trace-height identity / Kolyvagin Euler-system consequence for E2605,
and globally universal Fricke/modularity/analytic-arithmetic rank jets.
Never count this failed proof script as a mathematical theorem.
-/
namespace GPT6CM31GaussDescent
open FearlessSquarefreeAnalytic FearlessUniversalFricke
open Complex MeasureTheory Set

theorem ATTEMPT_actual_E2605_weakBSD_from_true_CM_form_complete :
    WeierstrassCurve.Affine.NumberField.WeakBSD (W 2605).toAffine := by
  have hall := every_positive_D31_form_equiv_to_actual_conductor_Heegner
  have hactual : ∀ a b c:ℤ,0<a→b^2-4*a*c=-31→
      ProperlyEquivalent (a,b,c) (217152800,-26390863,801829) ∨
      ProperlyEquivalent (a,b,c) (1520069600,-26390863,114547) ∨
      ProperlyEquivalent (a,b,c) (1520069600,1710831537,481383311) :=
    hall
  apply GPT6MomentOne.E2605_weakBSD_of_exact_first_REAL_half_moment_zero
  -- Open actual hard mathematics. No matter how complete the form
  -- classification, it doesn't assert an exact Neron-Tate Heegner
  -- trace height formula nor exact first central Mellin moment zero.
  aesop

theorem ATTEMPT_full_unrestricted_rational_BSD_from_complete_CM31 :
    type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  have hall := every_positive_D31_form_equiv_to_actual_conductor_Heegner
  -- Pure arithmetic for ONE quadratic imaginary discriminant is
  -- not an arbitrary-E arithmetic/analytic rank equality.
  aesop

#print axioms ATTEMPT_actual_E2605_weakBSD_from_true_CM_form_complete
#print axioms ATTEMPT_full_unrestricted_rational_BSD_from_complete_CM31
end GPT6CM31GaussDescent
