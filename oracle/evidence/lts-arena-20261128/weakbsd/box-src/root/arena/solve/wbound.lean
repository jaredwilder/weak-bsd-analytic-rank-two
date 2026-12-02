import Mathlib

open MeasureTheory Set Real

/-- W1 WEIGHT ENVELOPE, any rate b > 0: ∫_(1,∞) log t · e^{-bt} ≤ 4 e^{-b} / b². (log t ≤ t - 1 ≤ (2/b) e^{(b/2)(t-1)},
    then one exponential integral.) With b = c(k+1) and |a_k| ≤ k+1 the W1 tail is geometric. -/
theorem logexp_weight_le (b : ℝ) (hb : 0 < b) :
    ∫ t in Ioi (1 : ℝ), Real.log t * Real.exp (-(b * t)) ≤ 4 * Real.exp (-b) / b ^ 2 := by
  set g : ℝ → ℝ := fun t => (2 / b) * Real.exp (-(b / 2)) * Real.exp ((-(b / 2)) * t) with hg
  have hdom : ∀ t ∈ Ioi (1 : ℝ), Real.log t * Real.exp (-(b * t)) ≤ g t := by
    intro t ht
    have ht1 : 1 < t := ht
    have hl : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos (by linarith)
    have hy : (b / 2) * (t - 1) ≤ Real.exp ((b / 2) * (t - 1)) := by
      have := Real.add_one_le_exp ((b / 2) * (t - 1)); linarith
    have hl2 : Real.log t ≤ (2 / b) * Real.exp ((b / 2) * (t - 1)) := by
      have h2b : 0 < 2 / b := by positivity
      calc Real.log t ≤ t - 1 := hl
        _ = (2 / b) * ((b / 2) * (t - 1)) := by field_simp
        _ ≤ (2 / b) * Real.exp ((b / 2) * (t - 1)) := mul_le_mul_of_nonneg_left hy h2b.le
    calc Real.log t * Real.exp (-(b * t))
        ≤ (2 / b) * Real.exp ((b / 2) * (t - 1)) * Real.exp (-(b * t)) :=
          mul_le_mul_of_nonneg_right hl2 (Real.exp_pos _).le
      _ = g t := by
          simp only [hg]
          rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
          congr 2; ring
  have hgI : IntegrableOn g (Ioi 1) := by
    have h := integrableOn_exp_mul_Ioi (a := -(b / 2)) (by linarith) 1
    exact h.const_mul _
  have hfI : IntegrableOn (fun t => Real.log t * Real.exp (-(b * t))) (Ioi 1) := by
    refine hgI.mono' ?_ ?_
    · exact ((Real.continuousOn_log.mono (fun x hx => (lt_trans one_pos hx).ne')).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn).aestronglyMeasurable
        measurableSet_Ioi
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht => ?_)
      have ht1 : 1 < t := ht
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.log_nonneg ht1.le), abs_of_pos (Real.exp_pos _)]
      exact hdom t ht
  refine le_trans (setIntegral_mono_on hfI hgI measurableSet_Ioi hdom) (le_of_eq ?_)
  simp only [hg]
  rw [integral_const_mul, integral_exp_mul_Ioi (by linarith : -(b / 2) < 0) 1]
  have : Real.exp (-(b / 2)) * Real.exp (-(b / 2) * 1) = Real.exp (-b) := by
    rw [← Real.exp_add]; ring_nf
  field_simp
  have e2 : Real.exp (-(b / 2)) ^ 2 = Real.exp (-b) := by
    rw [sq, ← Real.exp_add]; ring_nf
  rw [e2]; norm_num

#print axioms logexp_weight_le
