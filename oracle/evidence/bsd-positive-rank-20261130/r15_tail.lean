
theorem integrableOn_exp_log {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x : ℝ => exp (-(a * x)) * Real.log x) (Ioi 1) := by
  have hx : IntegrableOn (fun x : ℝ => x ^ (1 : ℝ) * exp (-a * x ^ (1 : ℝ))) (Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num) (by norm_num) ha
  have hx1 : IntegrableOn (fun x : ℝ => x * exp (-(a * x))) (Ioi 1) := by
    refine (hx.mono_set (Ioi_subset_Ioi zero_le_one)).congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp [Real.rpow_one, neg_mul]
  refine Integrable.mono' hx1 ?_ ?_
  · exact ((continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn.mul
      (Real.continuousOn_log.mono (fun x (hx : 1 < x) => by simp; linarith))).aestronglyMeasurable
      measurableSet_Ioi
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall (fun x (hx : 1 < x) => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (exp_pos _).le (Real.log_nonneg hx.le))]
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < x)
    nlinarith [exp_pos (-(a * x))]

theorem tail_integral_tsum' {a : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (ha : ∀ k, |a k| ≤ k) :
    ∫ x in Ioi (1 : ℝ), Real.log x * ∑' k : ℕ, a k * exp (-(c * k * x)) =
      ∑' k : ℕ, a k * ∫ x in Ioi (1 : ℝ), exp (-((c * k) * x)) * Real.log x := by
  have ha0 : a 0 = 0 := by simpa using ha 0
  set G : ℕ → ℝ → ℝ := fun k x => a k * (exp (-((c * k) * x)) * Real.log x) with hGdef
  have hGint : ∀ k, Integrable (G k) (volume.restrict (Ioi 1)) := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [G, ha0]
    · exact (integrableOn_exp_log (by positivity : 0 < c * k)).const_mul (a k)
  have hbound : ∀ k, ∫ x in Ioi (1 : ℝ), ‖G k x‖ ≤ exp (-c * k) / c ^ 2 := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [G, ha0]; positivity
    · have hck : 0 < c * k := by positivity
      have hnn : ∀ x ∈ Ioi (1 : ℝ), ‖G k x‖ = |a k| * (exp (-((c * k) * x)) * Real.log x) := by
        intro x hx
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (exp_pos _).le (Real.log_nonneg (le_of_lt hx)))]
      rw [setIntegral_congr_fun measurableSet_Ioi hnn, integral_const_mul]
      have ht := exp_log_tail_le hck
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      calc |a k| * ∫ x in Ioi (1 : ℝ), exp (-((c * k) * x)) * Real.log x
          ≤ k * (exp (-(c * k)) / (c * k) ^ 2) := by
            apply mul_le_mul (ha k) ht (setIntegral_nonneg measurableSet_Ioi (fun x hx =>
              mul_nonneg (exp_pos _).le (Real.log_nonneg (le_of_lt hx)))) (by positivity)
        _ ≤ exp (-c * k) / c ^ 2 := by
            rw [show -(c * k) = -c * k by ring]
            have hkpos : (0 : ℝ) < k := by linarith
            have heq : (k : ℝ) * (exp (-c * k) / (c * k) ^ 2) = exp (-c * k) / c ^ 2 / k := by
              field_simp
            rw [heq]
            exact div_le_self (by positivity) hk1
  have hsum : Summable (fun k => ∫ x in Ioi (1 : ℝ), ‖G k x‖) := by
    refine Summable.of_nonneg_of_le (fun k => integral_nonneg (fun x => norm_nonneg _)) hbound ?_
    have hg : Summable (fun k : ℕ => exp (-c) ^ k) :=
      summable_geometric_of_lt_one (exp_pos _).le (exp_lt_one_iff.mpr (by linarith))
    refine (hg.div_const (c ^ 2)).congr (fun k => ?_)
    rw [← Real.exp_nat_mul]; ring_nf
  have hpt : ∀ x, Real.log x * ∑' k : ℕ, a k * exp (-(c * k * x)) = ∑' k, G k x := by
    intro x
    rw [← tsum_mul_left]
    congr 1; ext k; simp only [G]; ring_nf
  simp_rw [hpt]
  rw [← integral_tsum_of_summable_integral_norm hGint hsum]
  congr 1; ext k
  simp only [G]
  rw [integral_const_mul]
