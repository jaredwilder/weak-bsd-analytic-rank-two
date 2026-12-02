import SharperHeatTail
import UniversalComplexHeatPositive
import E2605FarHeatPositive
import E2605NoFarError
/-!
Actually apply the new ct>=3 universal decay theorem to the GENUINE
elliptic Euler coefficient heat kernel and to E2605's real heat F(t).
This lowers the cutoff by >21x compared to the team's previous ct>=64
theorem, without any modularity, BSD, or GZK assumptions.
-/
namespace GPT6ShortGrid
open GPT6SignedBridge GPT6CloseActualEuler FearlessSeriesBracket

theorem all_curves_real_heat_pos_of_ct_three
    (E : WeierstrassCurve ℚ) (c t : ℝ) (hct : 3 ≤ c*t) :
    0 < FearlessSeriesBracket.series
      (fun k : ℕ => ((E.LFunction (k+1)):ℝ)) c t := by
  have ha : ∀ k : ℕ, |((E.LFunction (k+1)):ℝ)| ≤ ((k:ℝ)+1)^2 := by
    intro k
    simpa only [Nat.cast_add,Nat.cast_one] using
      FearlessGlobal.elliptic_coefficient_bound E (k+1)
  have h0 : ((E.LFunction (0+1)):ℝ)=1 := by
    norm_num
    exact_mod_cast (WeierstrassCurve.LFunction_isMultiplicative E).map_one
  exact real_heat_positive_of_three _ ha h0 c t hct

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

theorem all_curves_original_complex_heat_re_positive_of_ct_three
    (E : WeierstrassCurve ℚ) (c t : ℝ)
    (hc : 0<c) (ht : 0<t) (hct : 3≤c*t) :
    0 < (FearlessUniversalMellin.heat E c t).re := by
  rw [actual_elliptic_complex_heat_real_eq_real_series E c t hc ht]
  exact all_curves_real_heat_pos_of_ct_three E c t hct

theorem actual_E2605_entire_F_pos_of_ct_three (t : ℝ)
    (hct : 3≤FearlessExplicit2605.C*t) :
    0 < FearlessExplicit2605.F t := by
  rw [GPT6CloseActualEuler.F_eq_generic_series]
  have h0 : GPT6CloseActualEuler.eCoeffs 0 = 1 := by
    change ((FearlessSquarefreeAnalytic.W 2605).LFunction 1:ℝ)=1
    exact_mod_cast GPT6FixedPoint.E2605_coefficient_1
  exact real_heat_positive_of_three
    GPT6CloseActualEuler.eCoeffs GPT6CloseActualEuler.eCoeffs_bound
    h0 FearlessExplicit2605.C t hct

theorem actual_E2605_far_M3_nonnegative_of_ct_three
    (T : ℝ) (hT : 1≤T) (hct : 3≤FearlessExplicit2605.C*T) :
    0 ≤ ∫ t in Set.Ioi T, Real.log t^3 * FearlessExplicit2605.F t := by
  apply MeasureTheory.setIntegral_nonneg measurableSet_Ioi
  intro t ht
  have hc : 0≤FearlessExplicit2605.C := FearlessExplicit2605.Cpos.le
  have hct' : 3 ≤ FearlessExplicit2605.C*t := by
    have := mul_le_mul_of_nonneg_left ht.le hc
    linarith
  have hF := actual_E2605_entire_F_pos_of_ct_three t hct'
  have hlog : 0≤Real.log t := Real.log_nonneg (hT.trans ht.le)
  exact mul_nonneg (pow_nonneg hlog _) hF.le

#print axioms all_curves_real_heat_pos_of_ct_three
#print axioms all_curves_original_complex_heat_re_positive_of_ct_three
#print axioms actual_E2605_entire_F_pos_of_ct_three
#print axioms actual_E2605_far_M3_nonnegative_of_ct_three
end GPT6ShortGrid
