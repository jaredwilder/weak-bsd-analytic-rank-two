import E2605FarHeatPositive
/-!
EXACT UNCONDITIONAL remote integral: the entire true E2605 heat Fourier
function is strictly positive for all t>=200000. Hence the real
log-cube third Mellin half-moment over any [T,infinity), T>=200000,
is nonnegative. This improves the previously used >=-1 bound to >=0,
without any numerical integral evaluator or unproved GZK.
-/
namespace GPT6SignedBridge
open MeasureTheory Set

theorem E2605_far_integral_nonnegative (T : ℝ) (hT : 200000 ≤ T) :
    0 ≤ ∫ t in Ioi T, Real.log t^3 * FearlessExplicit2605.F t := by
  apply MeasureTheory.setIntegral_nonneg measurableSet_Ioi
  intro t ht
  have htge : 200000 ≤ t := le_trans hT ht.le
  have hF := E2605_entire_infinite_heat_positive_far_out t htge
  have hLog : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
  exact mul_nonneg (pow_nonneg hLog _) hF.le

#print axioms E2605_far_integral_nonnegative
end GPT6SignedBridge
