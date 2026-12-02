import Mathlib

open MeasureTheory Set Real

/-- W1 HEAD LOWER BOUND, any rate b > 0 and any cut X ≥ 1: ∫_(1,∞) log t e^{-bt} ≥ log X · e^{-bX} / b
    (drop (1,X], use log t ≥ log X beyond X). For E_5 (b = c = 2π/√800, X = 4) this gives w_0 ≥ 2.566. -/
theorem logexp_weight_ge (b X : ℝ) (hb : 0 < b) (hX : 1 ≤ X) :
    Real.log X * Real.exp (-(b * X)) / b ≤ ∫ t in Ioi (1 : ℝ), Real.log t * Real.exp (-(b * t)) := by
  have hdomI : IntegrableOn (fun t : ℝ => t ^ (1 : ℝ) * Real.exp (-b * t)) (Ioi 1) := by
    have := (integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1) (p := 1) (b := b) (by norm_num) (by norm_num)
      hb).mono_set (Ioi_subset_Ioi zero_le_one)
    simpa [Real.rpow_one] using this
  have hfI : IntegrableOn (fun t => Real.log t * Real.exp (-(b * t))) (Ioi 1) := by
    refine hdomI.mono' ?_ ?_
    · exact ((Real.continuousOn_log.mono (fun x hx => (lt_trans one_pos hx).ne')).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn).aestronglyMeasurable
        measurableSet_Ioi
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht => ?_)
      have ht1 : 1 < t := ht
      have hlt : Real.log t ≤ t := le_trans (Real.log_le_sub_one_of_pos (by linarith)) (by linarith)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.log_nonneg ht1.le), abs_of_pos (Real.exp_pos _),
        Real.rpow_one, show -(b * t) = -b * t by ring]
      exact mul_le_mul_of_nonneg_right hlt (Real.exp_pos _).le
  -- ∫_(1,∞) ≥ ∫_(X,∞) ≥ ∫_(X,∞) log X e^{-bt} = log X e^{-bX}/b
  have hnn : ∀ t ∈ Ioi (1 : ℝ), 0 ≤ Real.log t * Real.exp (-(b * t)) := fun t ht =>
    mul_nonneg (Real.log_nonneg (le_of_lt ht)) (Real.exp_pos _).le
  have hsub : ∫ t in Ioi X, Real.log t * Real.exp (-(b * t)) ≤ ∫ t in Ioi (1 : ℝ), Real.log t * Real.exp (-(b * t)) :=
    setIntegral_mono_set hfI (ae_restrict_of_forall_mem measurableSet_Ioi hnn)
      (Filter.Eventually.of_forall (Ioi_subset_Ioi hX))
  refine le_trans ?_ hsub
  have hexpI : IntegrableOn (fun t => Real.log X * Real.exp (-b * t)) (Ioi X) :=
    (integrableOn_exp_mul_Ioi (a := -b) (by linarith) X).const_mul _
  have hfX : IntegrableOn (fun t => Real.log t * Real.exp (-(b * t))) (Ioi X) := hfI.mono_set (Ioi_subset_Ioi hX)
  have hmono := setIntegral_mono_on hexpI hfX measurableSet_Ioi (fun t ht => by
    have htX : X < t := ht
    rw [show -(b * t) = -b * t by ring]
    exact mul_le_mul_of_nonneg_right (Real.log_le_log (by linarith) htX.le) (Real.exp_pos _).le)
  refine le_trans (le_of_eq ?_) hmono
  rw [integral_const_mul, integral_exp_mul_Ioi (by linarith : -b < 0) X]
  rw [show -(b * X) = -b * X by ring]
  field_simp

#print axioms logexp_weight_ge
