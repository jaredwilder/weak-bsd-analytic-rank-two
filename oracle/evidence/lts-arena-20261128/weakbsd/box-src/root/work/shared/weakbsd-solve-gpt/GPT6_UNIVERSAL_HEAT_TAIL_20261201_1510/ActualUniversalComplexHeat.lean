import UniversalHeatTail
import FearlessUniversalMellin
import Mathlib
/-!
SOLVE campaign: identify our generic positive real Dirichlet heat series
with the REAL PART of the precise actual universal complex heat function
used in the GPT/Claude Fricke–Mellin reduction.

Consequences: unconditional positivity and nonzero actual complex heat
at all sufficiently large t, for EVERY rational elliptic curve E; and
nonnegative remote logarithmic moment tails at ALL orders j. Unlike
central rank comparison, this does not need modularity or BSD.
-/
namespace GPT6UniversalHeatTail
open MeasureTheory Set FearlessSeriesBracket
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

theorem real_elliptic_heat_eq_complex_actual
    (W : WeierstrassCurve ℚ) (c t : ℝ) :
    (realEllipticHeat W c t : ℂ) =
       FearlessUniversalMellin.heat W c t := by
  unfold realEllipticHeat FearlessUniversalMellin.heat
    FearlessSeriesBracket.series
  rw [Complex.ofReal_tsum]
  apply tsum_congr
  intro k
  have hexp : Real.exp (-(c * ((k:ℝ)+1) * t)) =
      (Real.exp (-(c*t)))^(k+1) := by
    rw [←Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hh : ((W.LFunction (k+1):ℝ):ℂ) =
      (W.LFunction (k+1):ℂ) := by push_cast; rfl
  unfold FearlessSeriesBracket.q
  rw [←hexp]
  push_cast
  ring

theorem universal_complex_heat_real_positive
    (W : WeierstrassCurve ℚ) (c t : ℝ)
    (hc : 0 < c)
    (ht : Real.log 1000 / c ≤ t) :
    0 < (FearlessUniversalMellin.heat W c t).re := by
  rw [←real_elliptic_heat_eq_complex_actual]
  simpa only [Complex.ofReal_re] using
    eventual_positive_all_rational_elliptic_for_large_t W c t hc ht

theorem universal_complex_heat_nonzero
    (W : WeierstrassCurve ℚ) (c t : ℝ)
    (hc : 0 < c)
    (ht : Real.log 1000 / c ≤ t) :
    FearlessUniversalMellin.heat W c t ≠ 0 := by
  have hp := universal_complex_heat_real_positive W c t hc ht
  intro hzero
  rw [hzero] at hp
  norm_num at hp

/-- Entire remote tail of any actual universal elliptic Mellin log
    moment is nonnegative, at ALL integer powers j, once we pass
    threshold max(1,log 1000/c). No numerical cutoff value guessed. -/
theorem universal_remote_log_moment_nonnegative
    (W : WeierstrassCurve ℚ) (c T : ℝ) (j : ℕ)
    (hc : 0 < c)
    (hTone : 1 ≤ T)
    (hTscale : Real.log 1000 / c ≤ T) :
    0 ≤ ∫ t in Ioi T,
        (Real.log t)^j *
        (FearlessUniversalMellin.heat W c t).re := by
  apply MeasureTheory.setIntegral_nonneg measurableSet_Ioi
  intro t ht
  have ht1 : 1 ≤ t := hTone.trans ht.le
  have htt : Real.log 1000 / c ≤ t := hTscale.trans ht.le
  exact mul_nonneg
    (pow_nonneg (Real.log_nonneg ht1) _)
    (universal_complex_heat_real_positive W c t hc htt).le

#print axioms real_elliptic_heat_eq_complex_actual
#print axioms universal_complex_heat_real_positive
#print axioms universal_complex_heat_nonzero
#print axioms universal_remote_log_moment_nonnegative
end GPT6UniversalHeatTail
