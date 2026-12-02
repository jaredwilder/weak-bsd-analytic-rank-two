import FearlessExplicitClose
import GZKReduction
/-!
This independent bridge removes the extra analytic integrability premise
from a positive-half-moment criterion for the rank-three curve E2605.
The classical Gross--Zagier--Kolyvagin implication remains an EXPLICIT
assumption and is NOT formalized in this file. The strict positive lower
bound remains an EXPLICIT numerical-assessment premise.
No claim of a universal weak BSD proof is made.
-/
namespace GPT6Audit
open FearlessExplicitClose FearlessSquarefreeAnalytic
open GPT6CloseRankThree MeasureTheory Set

theorem E2605_weakBSD_of_rigidity_and_positive_integral
    (hGZK : PublishedGZK2605)
    (hpositive : 0 < ∫ t in Ioi (1 : ℝ),
      Real.log t ^ 3 * FearlessExplicit2605.F t) :
    WeierstrassCurve.Affine.NumberField.WeakBSD (W 2605).toAffine := by
  apply FearlessExplicitClose.rank3_from_rank_one_theorem ?_ ?_
  · intro horder
    apply hGZK FearlessExplicitClose.L FearlessExplicitClose.continuation
    simpa using horder
  · exact ne_of_gt hpositive

#print axioms E2605_weakBSD_of_rigidity_and_positive_integral
end GPT6Audit
