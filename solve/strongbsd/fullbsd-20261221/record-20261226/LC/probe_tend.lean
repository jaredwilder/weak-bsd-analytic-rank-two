namespace FullBSDQ.LC

/-- LC13: the tail of an integrable function goes to 0: ∫ over (y, ∞) → 0 as y → ∞. For the period integrand this
is F(∞) = 0, the value of the tail integral at the pole of the torus coordinate. -/
theorem tail_tendsto_zero (f : ℝ → ℝ) (a : ℝ) (hf : MeasureTheory.IntegrableOn f (Set.Ioi a)) :
    Filter.Tendsto (fun y : ℝ => ∫ t in Set.Ioi y, f t) Filter.atTop (nhds 0) := by
  have h1 := MeasureTheory.intervalIntegral_tendsto_integral_Ioi a hf Filter.tendsto_id
  have h2 : Filter.Tendsto (fun y : ℝ => (∫ t in Set.Ioi a, f t) - ∫ t in a..y, f t) Filter.atTop
      (nhds ((∫ t in Set.Ioi a, f t) - ∫ t in Set.Ioi a, f t)) := tendsto_const_nhds.sub h1
  rw [sub_self] at h2
  refine h2.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop a] with y hy
  have h3 := intervalIntegral.integral_Ioi_sub_Ioi hf hy
  linarith

end FullBSDQ.LC

#print axioms FullBSDQ.LC.tail_tendsto_zero
