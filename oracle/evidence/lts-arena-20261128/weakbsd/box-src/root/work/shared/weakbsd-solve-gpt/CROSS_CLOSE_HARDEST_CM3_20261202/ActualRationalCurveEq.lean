import ActualInertPrimeEigenClosed
import CM71Kummer
import QuadraticTrace
/-! Exact equality of the original rational E2605 curve and its Lean models. -/
namespace CrossCloseCM3
open GPT62Morning CrossCloseMorning WeierstrassCurve WeierstrassCurve.Affine
theorem actual_rational_curve_equals_old : E0=EQ71 := by
  ext <;> norm_num [E0,CrossCloseE2605.E,FearlessSquarefreeAnalytic.W,
    FearlessSquarefreeCoeff.EnQ,EQ71,CrossCloseOdd.curve,WeierstrassCurve.baseChange]
#print axioms actual_rational_curve_equals_old
end CrossCloseCM3
