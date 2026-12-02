import Mathlib

open MeasureTheory Set Real

/-- The one-term weight is integrable and small, any rate b > 0: t ↦ log t · e^{-b t} is integrable on (1,∞) and its
    absolute integral is at most 1/b² (log t ≤ t and ∫_0^∞ t e^{-bt} = 1/b²). -/
theorem logexp_integrable (b : ℝ) (hb : 0 < b) :
    IntegrableOn (fun t => Real.log t * Real.exp (-(b * t))) (Ioi 1) := by
  have hg : IntegrableOn (fun t : ℝ => t ^ (1 : ℝ) * Real.exp (-b * t)) (Ioi 0) := by
    have := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1) (p := 1) (b := b) (by norm_num) (by norm_num) hb
    simpa using this
  have hg1 : IntegrableOn (fun t : ℝ => t ^ (1 : ℝ) * Real.exp (-b * t)) (Ioi 1) :=
    hg.mono_set (Ioi_subset_Ioi zero_le_one)
  refine hg1.mono' ?_ ?_
  · exact ((Real.continuousOn_log.mono (fun x hx => (lt_trans one_pos hx).ne')).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn).aestronglyMeasurable
      measurableSet_Ioi
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht => ?_)
    have ht1 : 1 < t := ht
    have hl0 : 0 ≤ Real.log t := Real.log_nonneg ht1.le
    have hlt : Real.log t ≤ t := le_trans (Real.log_le_sub_one_of_pos (by linarith)) (by linarith)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hl0, abs_of_pos (Real.exp_pos _), Real.rpow_one,
      show -(b * t) = -b * t by ring]
    exact mul_le_mul_of_nonneg_right hlt (Real.exp_pos _).le

/-- SWAP for the W1 log-moment, any coefficients and any per-term functions: if each term is integrable on (1,∞)
    and the absolute integrals are summable, ∫_(1,∞) Σ' f_k = Σ' ∫_(1,∞) f_k. -/
theorem logmoment_swap (f : ℕ → ℝ → ℝ) (hi : ∀ k, IntegrableOn (f k) (Ioi 1))
    (hs : Summable fun k => ∫ t in Ioi (1 : ℝ), ‖f k t‖) :
    ∫ t in Ioi (1 : ℝ), ∑' k, f k t = ∑' k, ∫ t in Ioi (1 : ℝ), f k t :=
  (integral_tsum_of_summable_integral_norm hi hs).symm

#print axioms logexp_integrable
#print axioms logmoment_swap
