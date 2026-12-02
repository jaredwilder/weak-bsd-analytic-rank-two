import ExactE2605FrickeUniqueness
import LinearZeroFreeComplexTime
import JensenDisk
/-!
NEW genuinely universal COMPLEX ELLIPTIC L-function q-series
CUSP DIVISOR CERTIFICATE: the ORIGINAL actual Hasse-Weil Fourier
series disk_E(z)=∑ a_n(E) z^n has analytic multiplicity EXACTLY ONE
at z=0 for EVERY rational Weierstrass curve E.

This goes beyond a nonzero-in-disk claim: a nonzero first coefficient
a1(E)=1, analytic continuation of the true normalized q-series,
and our certified disk_E(z)=z D_E(z) are COMPOSED in mathlib's
analyticOrderAt multiplicity, not a numerically inferred winding.

Analytic order at the q-cusp is NOT BSD central s=1 analytic rank.
It is an exact divisor/winding input for the Jensen contour program.
-/
namespace GPT6FrickeRigidity
open Complex Filter Metric
open scoped Topology
set_option maxHeartbeats 10000000
set_option maxRecDepth 10000

theorem actual_elliptic_fourier_cusp_order_exactly_one
    (E:WeierstrassCurve ℚ) :
    analyticOrderAt (FearlessUniversalFourier.disk E) 0 = (1:ℕ∞) := by
  have ha : AnalyticAt ℂ (fun z:ℂ=>z) 0 := analyticAt_id
  have hD : AnalyticAt ℂ (GPT6ComplexZeroFree.D E) 0 := by
    change AnalyticAt ℂ (FearlessJensen.D E) 0
    exact FearlessJensen.D_analytic E 0 (by norm_num)
  have hD0 : analyticOrderAt (GPT6ComplexZeroFree.D E) 0=0 := by
    apply hD.analyticOrderAt_eq_zero.mpr
    change FearlessJensen.D E 0 ≠ 0
    rw [FearlessJensen.D_zero]
    norm_num
  have hfactor : FearlessUniversalFourier.disk E =ᶠ[𝓝 (0:ℂ)]
      fun z:ℂ=>z*GPT6ComplexZeroFree.D E z := by
    have hball : Metric.ball (0:ℂ) 1 ∈ 𝓝 (0:ℂ) :=
      Metric.ball_mem_nhds (0:ℂ) (by norm_num)
    filter_upwards [hball] with z hz
    have hz1 : ‖z‖<1 := by
      simpa only [Metric.mem_ball,dist_zero_right] using hz
    exact GPT6ComplexZeroFree.actual_elliptic_fourier_disk_factor E z hz1
  rw [analyticOrderAt_congr hfactor]
  change analyticOrderAt ((fun z:ℂ=>z)*GPT6ComplexZeroFree.D E) 0 = 1
  rw [analyticOrderAt_mul ha hD]
  simpa only [show (fun z:ℂ=>z)=(id:ℂ→ℂ) by rfl,
    analyticOrderAt_id,hD0,add_zero]

#print axioms actual_elliptic_fourier_cusp_order_exactly_one
end GPT6FrickeRigidity
