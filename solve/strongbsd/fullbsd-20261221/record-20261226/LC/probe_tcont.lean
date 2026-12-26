namespace FullBSDQ.LC

/-- LC18: the tail integral of an integrable function is continuous in its lower end. -/
theorem tail_continuous (f : ℝ → ℝ) (hf : MeasureTheory.Integrable f) :
    Continuous (fun y : ℝ => ∫ t in Set.Ioi y, f t) := by
  have key : (fun y : ℝ => ∫ t in Set.Ioi y, f t) =
      fun y : ℝ => (∫ t in Set.Ioi (0 : ℝ), f t) - ∫ t in (0 : ℝ)..y, f t := by
    funext y
    have h := intervalIntegral.integral_Ioi_sub_Ioi' (hf.integrableOn (s := Set.Ioi (0 : ℝ)))
      (hf.integrableOn (s := Set.Ioi y))
    linarith
  rw [key]
  exact continuous_const.sub (intervalIntegral.continuous_primitive (fun a b => hf.intervalIntegrable) 0)

end FullBSDQ.LC

#print axioms FullBSDQ.LC.tail_continuous
