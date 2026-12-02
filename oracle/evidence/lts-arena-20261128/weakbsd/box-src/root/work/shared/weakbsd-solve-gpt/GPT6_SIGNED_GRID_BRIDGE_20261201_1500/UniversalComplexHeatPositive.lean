import UniversalRealHeatPositive
import FearlessUniversalMellin
/-!
Bring the unconditional ALL rational-elliptic real heat positivity theorem
directly back to the ORIGINAL complex heat used in the actual rational
weak-BSD conjecture. This is a genuine theorem about
FearlessUniversalMellin.heat (the LFunction Fourier/Mellin kernel),
not an alternate coefficient toy or analytic continuation assumption.
-/
namespace GPT6SignedBridge

private theorem actual_elliptic_complex_heat_real_eq_real_series
    (E : WeierstrassCurve ℚ) (c t : ℝ) (hc : 0 < c) (ht : 0 < t) :
    (FearlessUniversalMellin.heat E c t).re =
    FearlessSeriesBracket.series
      (fun k : ℕ => ((E.LFunction (k+1)):ℝ)) c t := by
  have hs := (FearlessUniversalMellin.heat_hasSum E c t hc ht).summable
  unfold FearlessUniversalMellin.heat FearlessSeriesBracket.series
  rw [Complex.re_tsum hs]
  apply tsum_congr
  intro k
  have heq : ((E.LFunction (k+1):ℂ) *
      (Real.exp (-(c * ((k:ℝ)+1) * t)):ℂ)).re =
      ((E.LFunction (k+1)):ℝ)*Real.exp (-(c * ((k:ℝ)+1) * t)) := by
    norm_cast
  rw [heq]
  unfold FearlessSeriesBracket.q
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem actual_universal_elliptic_complex_heat_real_strictly_positive
    (E : WeierstrassCurve ℚ) (c t : ℝ)
    (hc : 0 < c) (ht : 0 < t) (hct : 64 ≤ c*t) :
    0 < (FearlessUniversalMellin.heat E c t).re := by
  rw [actual_elliptic_complex_heat_real_eq_real_series E c t hc ht]
  exact every_rational_elliptic_real_heat_positive_far_out E c t hct

#print axioms actual_elliptic_complex_heat_real_eq_real_series
#print axioms actual_universal_elliptic_complex_heat_real_strictly_positive
end GPT6SignedBridge
