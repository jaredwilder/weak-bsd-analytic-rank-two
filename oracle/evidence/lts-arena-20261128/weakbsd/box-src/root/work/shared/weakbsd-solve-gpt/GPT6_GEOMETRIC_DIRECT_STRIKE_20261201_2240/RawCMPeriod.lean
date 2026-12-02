import ExactGaussPeriod
import E2605TrueWeakBSDLowLevelIff
import Mathlib
/-!
Remove the mysterious Gauss-sum denominator from the literal analytic
first-derivative period for the ACTUAL E2605 BSD problem.  The new
unnormalized period is a finite sum of genuine level-32 CM Fourier
evaluations.  For vanishing, the global nonzero Gauss normalization
is irrelevant.  The remaining sum cancellation is still open.
-/
namespace GPT6CompositeGauss
open GPT6HardGZK DirichletCharacter Complex MeasureTheory Set
set_option maxHeartbeats 10000000

noncomputable def rawE32TwistedH1 : ℂ :=
  ∫ t in Ioi (1:ℝ), (Real.log t:ℂ) *
     (∑ b:ZMod 2605, χ2605 b *
       FearlessUniversalFourier.disk E32Q
         ((Real.exp (-(FearlessExplicit2605.C*t)):ℂ) * ZMod.stdAddChar b))

theorem actual_E2605_first_moment_as_raw_E32_period :
  ((FearlessExplicitClose.H 1):ℂ) =
   (gaussSum χ2605 ZMod.stdAddChar / (2605:ℂ)) * rawE32TwistedH1 := by
  rw [actual_E2605_H1_exact_low_level_E32_integral]
  unfold lowLevelE32H1Integral rawE32TwistedH1
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  rw [div_eq_mul_inv, actual_gauss_inverse_exact]
  ring

#print axioms actual_E2605_first_moment_as_raw_E32_period
end GPT6CompositeGauss

namespace GPT6CompositeGauss
open GPT6HardGZK DirichletCharacter Complex MeasureTheory Set
set_option maxHeartbeats 10000000

private theorem scalar_nonzero :
  gaussSum χ2605 ZMod.stdAddChar / (2605:ℂ) ≠ 0 := by
  exact div_ne_zero actual_E2605_gauss_sum_ne_zero (by norm_num)

/-- Genuine original special-case weak BSD, not a toy:
precisely iff a single *unnormalized* CM period of E32 vanishes.
The period's vanishing is NOT asserted or smuggled in. -/
theorem actual_E2605_weakBSD_iff_raw_E32_twisted_period_zero :
  WeierstrassCurve.Affine.NumberField.WeakBSD
    (FearlessSquarefreeAnalytic.W 2605).toAffine ↔
    rawE32TwistedH1 = 0 := by
  rw [GPT6HardClose.E2605_weakBSD_iff_exact_first_half_Mellin_moment_zero]
  constructor
  · intro h
    have hc : ((FearlessExplicitClose.H 1):ℂ) = 0 := by rw [h]; rfl
    rw [actual_E2605_first_moment_as_raw_E32_period] at hc
    exact (mul_eq_zero.mp hc).resolve_left scalar_nonzero
  · intro h
    have hc := actual_E2605_first_moment_as_raw_E32_period
    rw [h, mul_zero] at hc
    exact_mod_cast hc

#print axioms actual_E2605_weakBSD_iff_raw_E32_twisted_period_zero
end GPT6CompositeGauss
