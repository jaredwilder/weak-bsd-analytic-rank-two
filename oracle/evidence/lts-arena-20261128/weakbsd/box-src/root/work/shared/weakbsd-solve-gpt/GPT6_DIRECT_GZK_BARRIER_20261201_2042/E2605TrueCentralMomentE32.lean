import E2605TrueHeatFromE32
import FearlessExplicitClose
import Mathlib
/-!
This directly attacks the EXACT hard gate H(1)=0. Unlike older CM
class arithmetic, this turns the literal central first Mellin moment
of the actual E2605 L-function into an explicit finite Gauss-character
period integral of the LOW LEVEL curve E1=X0(32). No numeric cutoff,
no replacement Fourier sequence, no assumed Gross-Zagier premise.

The remaining nonvanishing/vanishing question is the exact numerical
period cancellation, not generic character primitivity or q-relations.
-/
namespace GPT6HardGZK
open DirichletCharacter Complex MeasureTheory Set
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

noncomputable def lowLevelE32H1Integral : ℂ :=
  ∫ t in Ioi (1:ℝ), (Real.log t:ℂ) *
     ((∑ b:ZMod 2605, χ2605 b *
       FearlessUniversalFourier.disk E32Q
         ((Real.exp (-(FearlessExplicit2605.C*t)):ℂ) * ZMod.stdAddChar b)) /
         gaussSum χ2605 ZMod.stdAddChar)

/-- EXACT untruncated first derivative moment H(1) from the full
analytic continuation, now expressed as an explicit finite sum of
CM E1 Fourier values integrated against log(t). This is the ACTUAL
arithmetically decisive quantity equivalent to E2605 weak BSD. -/
theorem actual_E2605_H1_exact_low_level_E32_integral :
  ((FearlessExplicitClose.H 1):ℂ) = lowLevelE32H1Integral := by
  unfold FearlessExplicitClose.H lowLevelE32H1Integral
  simp only [pow_one]
  rw [← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Complex.ofReal_mul]
  rw [actual_E2605_BSD_heat_as_E32_Gauss_twist t (lt_trans zero_lt_one ht)]

/-- The sole remaining BSD first-derivative hard wall is equivalent
to the vanishing of the TRUE FINITE character-twisted CM period.
NO assertion that this cancellation has been proved. -/
theorem actual_E2605_H1_zero_iff_CM_E32_period_zero :
   FearlessExplicitClose.H 1=0 ↔ lowLevelE32H1Integral=0 := by
  constructor
  · intro h
    rw [← actual_E2605_H1_exact_low_level_E32_integral]
    rw [h]
    simp
  · intro h
    have hh : ((FearlessExplicitClose.H 1):ℂ)=0 := by
      rw [actual_E2605_H1_exact_low_level_E32_integral]
      exact h
    exact_mod_cast hh

#print axioms actual_E2605_H1_exact_low_level_E32_integral
#print axioms actual_E2605_H1_zero_iff_CM_E32_period_zero
end GPT6HardGZK
