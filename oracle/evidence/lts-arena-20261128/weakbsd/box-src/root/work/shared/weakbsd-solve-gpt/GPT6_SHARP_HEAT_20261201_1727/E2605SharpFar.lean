import SharpHeat2
import ActualEulerTail
import Audited2605Scale
/-!
EXACT ACTUAL E2605 infinite heat tail positivity from t>=5000,
rather than prior t>=200000. Uses the precise canonical conductor
scale (kernel-checked lower bound C>0.0004263803) and universal
ct>=2 quadratic remainder argument.
This bounds the INFINITE untruncated real Hasse-Weil Fourier heat,
not an arbitrary finite polynomial and not conditional on GZK.
-/
namespace GPT6SharpHeat
open GPT6CloseActualEuler FearlessSquarefreeAnalytic

theorem E2605_sharp_scale_product
    (t : ℝ) (ht : 5000 ≤ t) :
    2 ≤ FearlessExplicit2605.C*t := by
  obtain ⟨hl,hu⟩ := GPT6Audit.E2605_explicit_scale_bounds
  have ht0 : 0 ≤ t := by linarith
  have hC : (0:ℝ) ≤ FearlessExplicit2605.C := by linarith
  have hlo : (4263803/10000000000:ℝ)*t ≤
      FearlessExplicit2605.C*t :=
    mul_le_mul_of_nonneg_right hl.le ht0
  have hlower : (4263803/10000000000:ℝ)*5000 ≤
      (4263803/10000000000:ℝ)*t :=
    mul_le_mul_of_nonneg_left ht (by norm_num)
  linarith

theorem actual_E2605_entire_heat_positive_from_5000
    (t : ℝ) (ht : 5000 ≤ t) :
    0 < FearlessExplicit2605.F t := by
  have hct := E2605_sharp_scale_product t ht
  have h := every_rational_elliptic_real_heat_positive_ct_two
    (W 2605) FearlessExplicit2605.C t hct
  rw [GPT6CloseActualEuler.F_eq_generic_series]
  change 0 < FearlessSeriesBracket.series eCoeffs FearlessExplicit2605.C t at h
  exact h

theorem actual_E2605_third_remote_moment_nonnegative_from_5000
    (T : ℝ) (hT : 5000 ≤ T) :
    0 ≤ ∫ t in Set.Ioi T,
        (Real.log t)^3 * FearlessExplicit2605.F t := by
  apply MeasureTheory.setIntegral_nonneg measurableSet_Ioi
  intro t ht
  have ht' : 5000 ≤ t := hT.trans ht.le
  have htOne : 1 ≤ t := by linarith
  exact mul_nonneg (pow_nonneg (Real.log_nonneg htOne) _)
    (actual_E2605_entire_heat_positive_from_5000 t ht').le

#print axioms E2605_sharp_scale_product
#print axioms actual_E2605_entire_heat_positive_from_5000
#print axioms actual_E2605_third_remote_moment_nonnegative_from_5000
end GPT6SharpHeat
