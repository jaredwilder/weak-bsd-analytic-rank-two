
/-- /solve step 14: THE MESH LOWER BOUND, general. For any increasing mesh u 0 = 1 ≤ u 1 ≤ … ≤ u M, the
mesh sum Σ log(u i)·(e^{-a u i} - e^{-a u (i+1)})/a is a lower bound for ∫₁^∞ e^{-ax} log x. -/
theorem mesh_lower_bound {a : ℝ} (ha : 0 < a) (u : ℕ → ℝ) (hu0 : u 0 = 1) (hmono : Monotone u) (M : ℕ) :
    ∑ i ∈ Finset.range M, Real.log (u i) * ((exp (-(a * u i)) - exp (-(a * u (i + 1)))) / a) ≤
      ∫ x in Ioi (1 : ℝ), exp (-(a * x)) * Real.log x := by
  have hu1 : ∀ i, 1 ≤ u i := fun i => hu0 ▸ hmono (Nat.zero_le i)
  have hf : ∀ i, IntervalIntegrable (fun x => exp (-(a * x)) * Real.log x) MeasureTheory.volume (u i) (u (i + 1)) := by
    intro i
    refine (ContinuousOn.intervalIntegrable ?_)
    refine (by fun_prop : Continuous fun x => exp (-(a * x))).continuousOn.mul
      (Real.continuousOn_log.mono (fun x hx => ?_))
    rw [uIcc_of_le (hmono (Nat.le_succ i))] at hx
    simp; linarith [hx.1, hu1 i]
  calc ∑ i ∈ Finset.range M, Real.log (u i) * ((exp (-(a * u i)) - exp (-(a * u (i + 1)))) / a)
      ≤ ∑ i ∈ Finset.range M, ∫ x in (u i)..(u (i + 1)), exp (-(a * x)) * Real.log x := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        rw [← integral_exp_neg_mul a (u i) (u (i + 1)) ha.ne']
        exact (bracket_exp_log (hu1 i) (hmono (Nat.le_succ i))).1
    _ = ∫ x in (u 0)..(u M), exp (-(a * x)) * Real.log x :=
        intervalIntegral.sum_integral_adjacent_intervals (fun i _ => hf i)
    _ ≤ ∫ x in Ioi (1 : ℝ), exp (-(a * x)) * Real.log x := by
        rw [hu0, intervalIntegral.integral_of_le (hu0 ▸ hmono (Nat.zero_le M))]
        refine MeasureTheory.setIntegral_mono_set (integrableOn_exp_log ha) ?_ ?_
        · refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioi).mpr
            (Filter.Eventually.of_forall (fun x (hx : 1 < x) => ?_))
          exact mul_nonneg (exp_pos _).le (Real.log_nonneg hx.le)
        · exact Filter.Eventually.of_forall (fun x hx => hx.1)
