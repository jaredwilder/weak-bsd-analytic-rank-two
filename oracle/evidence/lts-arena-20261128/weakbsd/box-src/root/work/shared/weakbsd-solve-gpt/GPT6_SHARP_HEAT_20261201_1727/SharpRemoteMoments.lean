import ZeroCountSharp
/-!
ALL-RATIONAL-ELLIPTIC remote Mellin tail integral positivity at
EVERY nonnegative integer log-moment order, with sharper ct>=3 rather
than prior c*t>=64 or c*t>=log 1000.
The actual complex heat integral is taken using its REAL PART, not an
invented approximation or modularity assumption.
-/
namespace GPT6SharpHeat
open MeasureTheory Set

theorem every_rational_elliptic_remote_log_moment_nonnegative_ct_three
    (E : WeierstrassCurve ℚ) (c T : ℝ) (j : ℕ)
    (hc : 0 < c) (hT : 1 ≤ T) (hct : 3 ≤ c*T) :
    0 ≤ ∫ t in Ioi T,
        (Real.log t)^j * (FearlessUniversalMellin.heat E c t).re := by
  apply MeasureTheory.setIntegral_nonneg measurableSet_Ioi
  intro t ht
  have htOne : 1 ≤ t := hT.trans ht.le
  have htpos : 0 < t := by linarith
  have hct' : 3 ≤ c*t := by
    nlinarith [mul_nonneg hc.le (sub_nonneg.mpr ht.le)]
  exact mul_nonneg (pow_nonneg (Real.log_nonneg htOne) _)
    (every_rational_elliptic_complex_heat_positive_ct_three E c t hc htpos hct').le

theorem every_rational_elliptic_heat_nonzero_ct_three
    (E : WeierstrassCurve ℚ) (c t : ℝ)
    (hc : 0 < c) (ht : 0 < t) (hct : 3 ≤ c*t) :
    FearlessUniversalMellin.heat E c t ≠ 0 := by
  intro hzero
  have hh := every_rational_elliptic_complex_heat_positive_ct_three
    E c t hc ht hct
  rw [hzero] at hh
  norm_num at hh

#print axioms every_rational_elliptic_remote_log_moment_nonnegative_ct_three
#print axioms every_rational_elliptic_heat_nonzero_ct_three
end GPT6SharpHeat
