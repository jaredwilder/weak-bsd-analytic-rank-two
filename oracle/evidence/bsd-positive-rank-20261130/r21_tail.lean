
/-- /solve step 16: THE TAIL BEYOND X, explicit (halving trick on t3_r13). -/
theorem tail_beyond_le {a X : ℝ} (ha : 0 < a) (hX : 1 ≤ X) :
    ∫ x in Ioi X, exp (-(a * x)) * Real.log x ≤ exp (-(a * X) / 2) * (exp (-(a / 2)) / (a / 2) ^ 2) := by
  have ha2 : 0 < a / 2 := by linarith
  have hint2 := integrableOn_exp_log ha2
  have hsub : Ioi X ⊆ Ioi (1 : ℝ) := fun x (hx : X < x) => lt_of_le_of_lt hX hx
  calc ∫ x in Ioi X, exp (-(a * x)) * Real.log x
      ≤ ∫ x in Ioi X, exp (-(a * X) / 2) * (exp (-(a / 2 * x)) * Real.log x) := by
        refine MeasureTheory.setIntegral_mono_on ((integrableOn_exp_log ha).mono_set hsub)
          ((hint2.mono_set hsub).const_mul _) measurableSet_Ioi (fun x (hx : X < x) => ?_)
        have hl : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
        rw [← mul_assoc, ← exp_add]
        apply mul_le_mul_of_nonneg_right _ hl
        apply exp_le_exp.mpr
        nlinarith
    _ = exp (-(a * X) / 2) * ∫ x in Ioi X, exp (-(a / 2 * x)) * Real.log x := integral_const_mul _ _
    _ ≤ exp (-(a * X) / 2) * ∫ x in Ioi (1 : ℝ), exp (-(a / 2 * x)) * Real.log x := by
        apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
        refine MeasureTheory.setIntegral_mono_set hint2 ?_ (Filter.Eventually.of_forall hsub)
        refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioi).mpr
          (Filter.Eventually.of_forall (fun x (hx : 1 < x) => ?_))
        exact mul_nonneg (exp_pos _).le (Real.log_nonneg hx.le)
    _ ≤ exp (-(a * X) / 2) * (exp (-(a / 2)) / (a / 2) ^ 2) :=
        mul_le_mul_of_nonneg_left (exp_log_tail_le ha2) (exp_pos _).le

/-- THE MESH UPPER BOUND, general: ∫₁^∞ e^{-ax} log x ≤ mesh upper sum + explicit tail beyond u M. -/
theorem mesh_upper_bound {a : ℝ} (ha : 0 < a) (u : ℕ → ℝ) (hu0 : u 0 = 1) (hmono : Monotone u) (M : ℕ) :
    ∫ x in Ioi (1 : ℝ), exp (-(a * x)) * Real.log x ≤
      ∑ i ∈ Finset.range M, Real.log (u (i + 1)) * ((exp (-(a * u i)) - exp (-(a * u (i + 1)))) / a) +
        exp (-(a * u M) / 2) * (exp (-(a / 2)) / (a / 2) ^ 2) := by
  have hu1 : ∀ i, 1 ≤ u i := fun i => hu0 ▸ hmono (Nat.zero_le i)
  have hf : ∀ i, IntervalIntegrable (fun x => exp (-(a * x)) * Real.log x) MeasureTheory.volume (u i) (u (i + 1)) := by
    intro i
    refine (ContinuousOn.intervalIntegrable ?_)
    refine (by fun_prop : Continuous fun x => exp (-(a * x))).continuousOn.mul
      (Real.continuousOn_log.mono (fun x hx => ?_))
    rw [uIcc_of_le (hmono (Nat.le_succ i))] at hx
    simp; linarith [hx.1, hu1 i]
  have hI := integrableOn_exp_log ha
  have hsplit : ∫ x in Ioi (1 : ℝ), exp (-(a * x)) * Real.log x =
      (∫ x in (1 : ℝ)..(u M), exp (-(a * x)) * Real.log x) + ∫ x in Ioi (u M), exp (-(a * x)) * Real.log x := by
    rw [intervalIntegral.integral_of_le (hu1 M), ← MeasureTheory.setIntegral_union
      (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi (hI.mono_set Ioc_subset_Ioi_self)
      (hI.mono_set (Ioi_subset_Ioi (hu1 M))), Ioc_union_Ioi_eq_Ioi (hu1 M)]
  rw [hsplit]
  apply add_le_add _ (tail_beyond_le ha (hu1 M))
  rw [← hu0, ← intervalIntegral.sum_integral_adjacent_intervals (fun i _ => hf i)]
  refine Finset.sum_le_sum (fun i _ => ?_)
  rw [← integral_exp_neg_mul a (u i) (u (i + 1)) ha.ne']
  exact (bracket_exp_log (hu1 i) (hmono (Nat.le_succ i))).2
