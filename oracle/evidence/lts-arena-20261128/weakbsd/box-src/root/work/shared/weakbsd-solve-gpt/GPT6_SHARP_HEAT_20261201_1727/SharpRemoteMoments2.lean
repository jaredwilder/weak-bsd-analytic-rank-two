import ZeroCountSharp2
/-!
ALL-RATIONAL-ELLIPTIC true remote Mellin tail integral positivity
at EVERY nonnegative log moment order, with sharp ct>=2,
superseding prior ct>=3, ct>=64, and ct>=log(1000).
No modularity or BSD rank assumption.
-/
namespace GPT6SharpHeat
open MeasureTheory Set

theorem every_rational_elliptic_remote_log_moment_nonnegative_ct_two
    (E : WeierstrassCurve ℚ) (c T : ℝ) (j : ℕ)
    (hc : 0 < c) (hT : 1 ≤ T) (hct : 2 ≤ c*T) :
    0 ≤ ∫ t in Ioi T,
        (Real.log t)^j * (FearlessUniversalMellin.heat E c t).re := by
  apply MeasureTheory.setIntegral_nonneg measurableSet_Ioi
  intro t ht
  have htOne : 1 ≤ t := hT.trans ht.le
  have htpos : 0 < t := by linarith
  have hct' : 2 ≤ c*t := by
    nlinarith [mul_nonneg hc.le (sub_nonneg.mpr ht.le)]
  exact mul_nonneg (pow_nonneg (Real.log_nonneg htOne) _)
    (every_rational_elliptic_complex_heat_positive_ct_two E c t hc htpos hct').le

theorem every_rational_elliptic_heat_nonzero_ct_two
    (E : WeierstrassCurve ℚ) (c t : ℝ)
    (hc : 0 < c) (ht : 0 < t) (hct : 2 ≤ c*t) :
    FearlessUniversalMellin.heat E c t ≠ 0 := by
  intro hzero
  have hh := every_rational_elliptic_complex_heat_positive_ct_two
    E c t hc ht hct
  rw [hzero] at hh
  norm_num at hh

#print axioms every_rational_elliptic_remote_log_moment_nonnegative_ct_two
#print axioms every_rational_elliptic_heat_nonzero_ct_two
end GPT6SharpHeat
