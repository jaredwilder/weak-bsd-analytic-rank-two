import GZKPositiveHalf
import FearlessExplicitClose
/-! Finished CLEAN arithmetic-analytic closure for E2605 from exactly two
explicit undischarged inputs: formal GZK analytic rank one => MW rank one,
and positive explicit real third heat half moment. Rapid integrability,
functional equation, Euler match and arithmetic rank three are discharged. -/
namespace GPT6CloseRankThree
open FearlessExplicit2605 FearlessSquarefreeAnalytic FearlessClose2605Final
open Complex MeasureTheory Set

theorem E2605_BSD_of_gzk_and_positive_half_two_inputs
    (hGZK : PublishedGZK2605)
    (hpositive : 0 < ∫ t in Ioi (1 : ℝ),
      Real.log t ^ 3 * FearlessExplicit2605.F t) :
    WeierstrassCurve.Affine.NumberField.WeakBSD (W 2605).toAffine := by
  exact E2605_BSD_of_gzk_and_positive_half hGZK
    (FearlessExplicitClose.moment_integrable 3) hpositive

#print axioms E2605_BSD_of_gzk_and_positive_half_two_inputs
end GPT6CloseRankThree
