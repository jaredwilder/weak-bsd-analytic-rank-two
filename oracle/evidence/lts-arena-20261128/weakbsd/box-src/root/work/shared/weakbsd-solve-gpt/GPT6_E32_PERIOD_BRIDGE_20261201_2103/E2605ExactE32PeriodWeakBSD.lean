import E2605TrueCentralMomentE32
import K5000FirstMomentOnly
import Mathlib
/-!
EXACT NEW CROSS-AGENT SINGLE-SCALAR BSD NORMAL FORM FOR E2605.

Combines:
  1. GPT6HardClose: full 5000-true-coefficient + 128 signed panels
     produce unconditional central cubic moment >0 and actual
     E2605 WeakBSD ↔ real H(1)=0.
  2. GPT6HardGZK: full actual chi2605/Jacobi/primitive-conductor
     Gauss twisting of the genuine low-level E32 Fourier heat,
     including nonzero Gauss denominator and exact equality
     (H(1):Complex) = lowLevelE32H1Integral.

Final theorem:
 Actual E2605 WeakBSD ↔ EXACT finite-ZMod-character weighted
 LOW LEVEL E32 complex Fourier period = 0.

Absolutely NO claim that the remaining complex period vanishes.
This is one genuinely equivalent, auditable, algebraically
structured alternative to a giant GZK theorem. All analytic
and numeric premises are true compiled peer kernel theorems.
-/
namespace GPT6PeriodBridge
open FearlessSquarefreeAnalytic GPT6HardGZK GPT6HardClose

theorem E2605_weakBSD_iff_exact_E32_CM_Gauss_period_zero :
    WeierstrassCurve.Affine.NumberField.WeakBSD (W 2605).toAffine ↔
      GPT6HardGZK.lowLevelE32H1Integral = 0 := by
  exact GPT6HardClose.E2605_weakBSD_iff_exact_first_half_Mellin_moment_zero.trans
    GPT6HardGZK.actual_E2605_H1_zero_iff_CM_E32_period_zero

theorem E2605_weakBSD_of_exact_E32_CM_Gauss_period_zero
    (h : GPT6HardGZK.lowLevelE32H1Integral = 0) :
    WeierstrassCurve.Affine.NumberField.WeakBSD (W 2605).toAffine :=
  E2605_weakBSD_iff_exact_E32_CM_Gauss_period_zero.mpr h

theorem E2605_CM_Gauss_period_zero_of_weakBSD
    (h : WeierstrassCurve.Affine.NumberField.WeakBSD (W 2605).toAffine) :
    GPT6HardGZK.lowLevelE32H1Integral = 0 :=
  E2605_weakBSD_iff_exact_E32_CM_Gauss_period_zero.mp h

#print axioms E2605_weakBSD_iff_exact_E32_CM_Gauss_period_zero
#print axioms E2605_weakBSD_of_exact_E32_CM_Gauss_period_zero
#print axioms E2605_CM_Gauss_period_zero_of_weakBSD
end GPT6PeriodBridge
