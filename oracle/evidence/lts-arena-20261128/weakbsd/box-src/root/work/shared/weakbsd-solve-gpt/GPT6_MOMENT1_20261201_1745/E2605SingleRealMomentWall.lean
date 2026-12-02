import E2605SingleMomentWall
import FearlessOddMomentHalf
/-!
EXACT MOST FOCUSED E2605 BSD MISSING HYPOTHESIS:
one concrete REAL integral, the first odd central Mellin half moment,
equals zero. No GZK hypothesis at all.
The rank-three CM arithmetic, analytic continuation, and POSITIVE
THIRD CENTRAL MOMENT are all now unconditional kernel theorems.
We prove the exact normalization moment(C,1) =
  ↑(2*∫_{1}^{infty}log(t)*F_E2605(t) dt).
Therefore E2605 WeakBSD follows from only a single exact REAL
moment vanishing. This equality is NOT asserted as proven.
-/
namespace GPT6MomentOne
open FearlessExplicit2605 FearlessSemiprimeRank3
open FearlessSquarefreeAnalytic FearlessClose2605Final
open Complex MeasureTheory Set
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem E2605_first_complex_moment_eq_real_integral :
    FearlessSemiprimeRank3.moment FearlessExplicit2605.C 1 =
      ((∫ t in Ioi (0 : ℝ),
           Real.log t ^ 1 * FearlessExplicit2605.F t : ℝ) : ℂ) := by
  unfold FearlessSemiprimeRank3.moment
  have heq :
      (fun t : ℝ => Real.log t ^ 1 • FearlessUniversalMellin.heat (W 2605)
         FearlessExplicit2605.C t) =
      (fun t : ℝ => ((Real.log t ^ 1 * FearlessExplicit2605.F t : ℝ) : ℂ)) := by
    funext t
    rw [FearlessExplicit2605.heat_eq]
    simp [smul_eq_mul]
  rw [heq]
  exact (integral_ofReal (μ := volume.restrict (Ioi (0 : ℝ))) (𝕜 := ℂ)
    (f := fun t : ℝ => Real.log t ^ 1 * FearlessExplicit2605.F t))

theorem E2605_first_complex_moment_eq_twice_real_half :
    FearlessSemiprimeRank3.moment FearlessExplicit2605.C 1 =
      ((2 * (∫ t in Ioi (1 : ℝ),
        Real.log t ^ 1 * FearlessExplicit2605.F t) : ℝ) : ℂ) := by
  rw [E2605_first_complex_moment_eq_real_integral,
    FearlessOddMomentHalf.odd_moment_half 1 (by decide)
      FearlessExplicit2605.F FearlessExplicit2605.real_FE
      (FearlessExplicitClose.moment_integrable 1)]

theorem E2605_weakBSD_of_exact_first_REAL_half_moment_zero
    (hfirst : (∫ t in Ioi (1 : ℝ),
        Real.log t * FearlessExplicit2605.F t) = 0) :
    WeierstrassCurve.Affine.NumberField.WeakBSD (W 2605).toAffine := by
  apply E2605_weakBSD_of_exact_first_central_moment_zero
  rw [E2605_first_complex_moment_eq_twice_real_half]
  simp [hfirst]

#print axioms E2605_first_complex_moment_eq_real_integral
#print axioms E2605_first_complex_moment_eq_twice_real_half
#print axioms E2605_weakBSD_of_exact_first_REAL_half_moment_zero
end GPT6MomentOne
