namespace FullBSDQ.LC

/-- LC13: the whole-line integral splits at any real e into the part up to e and the tail beyond e. -/
theorem whole_split (f : ℝ → ℝ) (hf : MeasureTheory.Integrable f) (e : ℝ) :
    (∫ x, f x) = (∫ x in Set.Iic e, f x) + ∫ x in Set.Ioi e, f x := by
  first
    | exact (MeasureTheory.integral_Iic_add_Ioi hf.integrableOn hf.integrableOn).symm
    | exact (intervalIntegral.integral_Iic_add_Ioi hf.integrableOn hf.integrableOn).symm
    | (rw [← MeasureTheory.integral_add_compl measurableSet_Iic hf, Set.compl_Iic])

end FullBSDQ.LC

#print axioms FullBSDQ.LC.whole_split
