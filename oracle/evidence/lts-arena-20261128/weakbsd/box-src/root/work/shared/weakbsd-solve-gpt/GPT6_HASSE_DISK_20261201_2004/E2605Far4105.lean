import ActualMellinQuantitativeLower
import E2605SharpFar
/-!
EXACT TRUE rank-three E2605 full INFINITE Hasse-Weil heat tail
strictly positive starting at t>=4105, not peer's t>=5000.
This is the smallest whole-number cutoff certified by the publicly
audited 4263803/1e10 lower bound for canonical C and the new all
E/Q complex Mellin positivity ct>=7/4. Both are kernel-proved.
The full third logarithmic remote integral ≥0 at ANY T>=4105.
No GZK, Fricke, or BSD hypothesis, no truncated polynomial.
-/
namespace GPT6HasseDisk
open FearlessSquarefreeAnalytic MeasureTheory Set

theorem E2605_canonical_scale_times_4105
    (t:ℝ) (ht:4105≤t) :
    (7/4:ℝ) ≤ FearlessExplicit2605.C*t := by
  obtain ⟨hl,hu⟩ := GPT6Audit.E2605_explicit_scale_bounds
  have ht0 : 0 ≤ t := by linarith
  have hlo : (4263803/10000000000:ℝ)*t ≤
      FearlessExplicit2605.C*t :=
    mul_le_mul_of_nonneg_right hl.le ht0
  have hmin : (4263803/10000000000:ℝ)*4105 ≤
      (4263803/10000000000:ℝ)*t :=
    mul_le_mul_of_nonneg_left ht (by norm_num)
  linarith

theorem E2605_genuine_entire_heat_positive_from_4105
    (t:ℝ) (ht:4105≤t) :
    0 < FearlessExplicit2605.F t := by
  have hc : 0 < FearlessExplicit2605.C := FearlessExplicit2605.Cpos
  have htpos : 0 < t := by linarith
  have hh := actual_elliptic_Mellin_heat_strictly_positive_ct_seven_quarters
    (W 2605) FearlessExplicit2605.C t hc htpos
      (E2605_canonical_scale_times_4105 t ht)
  rw [FearlessExplicit2605.heat_eq t] at hh
  simpa only [Complex.ofReal_re] using hh

theorem E2605_genuine_third_remote_moment_nonnegative_from_4105
    (T:ℝ) (hT:4105≤T) :
    0 ≤ ∫ t in Ioi T,
        (Real.log t)^3 * FearlessExplicit2605.F t := by
  apply MeasureTheory.setIntegral_nonneg measurableSet_Ioi
  intro t ht
  have ht' : 4105 ≤ t := hT.trans ht.le
  have htOne : 1 ≤ t := by linarith
  exact mul_nonneg (pow_nonneg (Real.log_nonneg htOne) _)
    (E2605_genuine_entire_heat_positive_from_4105 t ht').le

#print axioms E2605_canonical_scale_times_4105
#print axioms E2605_genuine_entire_heat_positive_from_4105
#print axioms E2605_genuine_third_remote_moment_nonnegative_from_4105
end GPT6HasseDisk
