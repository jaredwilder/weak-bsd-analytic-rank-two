
/- 36a1 completed L-function: the two scaled CM lattice blocks (x = 1 mod 6, y even) and (x = 4 mod 6, y odd). -/
noncomputable def LambdaC36 (s : ℂ) : ℂ :=
  (cmFEPairS ((1 / 6 : ℝ) : UnitAddCircle) ((0 : ℝ) : UnitAddCircle) 36 12 (by norm_num) (by norm_num)).Λ s +
  (cmFEPairS ((2 / 3 : ℝ) : UnitAddCircle) ((1 / 2 : ℝ) : UnitAddCircle) 36 12 (by norm_num) (by norm_num)).Λ s

theorem LambdaC36_differentiable : Differentiable ℂ LambdaC36 := fun s =>
  (cmFEPairS_differentiable _ _ _ _ _ _ s).add (cmFEPairS_differentiable _ _ _ _ _ _ s)

#print axioms LambdaC36_differentiable
