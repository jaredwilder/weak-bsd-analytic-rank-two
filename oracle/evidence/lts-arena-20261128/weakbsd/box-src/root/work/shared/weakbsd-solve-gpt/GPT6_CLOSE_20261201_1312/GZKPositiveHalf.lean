import GZKExplicit2605
import FearlessOddMomentHalf
/-!
Fixed-point bridge from a positive REAL tail integral on t>1 to BSD for
y²=x³−2605²x. It keeps both genuine open inputs explicit: (1) the published
Gross--Zagier--Kolyvagin low-rank theorem, which is not yet formalized here,
and (2) a rigorously certified positivity of a specific heat integral.
This bridge is a Lean proof, not a proof of either hypothesis.
-/
namespace GPT6CloseRankThree
open FearlessExplicit2605 FearlessSemiprimeRank3
open FearlessSquarefreeAnalytic FearlessClose2605Final
open Complex MeasureTheory Set

theorem moment_three_eq_real_integral :
    FearlessSemiprimeRank3.moment FearlessExplicit2605.C 3 =
      ((∫ t in Ioi (0 : ℝ), Real.log t ^ 3 * FearlessExplicit2605.F t : ℝ) : ℂ) := by
  unfold FearlessSemiprimeRank3.moment
  have heq :
      (fun t : ℝ => Real.log t ^ 3 • FearlessUniversalMellin.heat (W 2605)
         FearlessExplicit2605.C t) =
      (fun t : ℝ => ((Real.log t ^ 3 * FearlessExplicit2605.F t : ℝ) : ℂ)) := by
    funext t
    rw [FearlessExplicit2605.heat_eq]
    simp [smul_eq_mul]
  rw [heq]
  exact (integral_ofReal (μ := volume.restrict (Ioi (0 : ℝ))) (𝕜 := ℂ)
    (f := fun t : ℝ => Real.log t ^ 3 * FearlessExplicit2605.F t))

/-- The nonzero positive half-tail required to close E2605 is the *real*
integral from 1 to infinity, not a synthetic rank certificate. -/
theorem E2605_BSD_of_gzk_and_positive_half
    (hGZK : PublishedGZK2605)
    (hint : IntegrableOn
      (fun t : ℝ => Real.log t ^ 3 * FearlessExplicit2605.F t)
      (Ioi (0 : ℝ)))
    (hpositive : 0 < ∫ t in Ioi (1 : ℝ),
      Real.log t ^ 3 * FearlessExplicit2605.F t) :
    WeierstrassCurve.Affine.NumberField.WeakBSD (W 2605).toAffine := by
  apply (E2605_explicit_third_only hGZK).mpr
  rw [moment_three_eq_real_integral,
    FearlessOddMomentHalf.odd_moment_half 3 (by decide)
      FearlessExplicit2605.F FearlessExplicit2605.real_FE hint]
  exact_mod_cast (ne_of_gt (mul_pos (by norm_num : (0 : ℝ) < 2) hpositive))

#print axioms moment_three_eq_real_integral
#print axioms E2605_BSD_of_gzk_and_positive_half
end GPT6CloseRankThree
