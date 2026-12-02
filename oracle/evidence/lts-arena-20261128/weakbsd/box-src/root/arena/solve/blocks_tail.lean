
/-- SUM-OF-BLOCKS template for a character-twisted CM L-function: a finite family of scaled CM pairs,
    block i with shifts (a i, b i) and complex weight w i (e.g. χ_n of the residue class). -/
noncomputable def blockLambda {ι : Type*} (S : Finset ι) (w : ι → ℂ) (a b : ι → UnitAddCircle)
    (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) (s : ℂ) : ℂ :=
  ∑ i ∈ S, w i * (cmFEPairS (a i) (b i) α β hα hβ).Λ s

/-- Every block sum is entire (the first analytic wall of the twisted close, for ANY weights and shifts). -/
theorem blockLambda_differentiable {ι : Type*} (S : Finset ι) (w : ι → ℂ) (a b : ι → UnitAddCircle)
    (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) :
    Differentiable ℂ (blockLambda S w a b α β hα hβ) := by
  intro s
  unfold blockLambda
  exact DifferentiableAt.fun_sum (fun i _ =>
    (differentiableAt_const _).mul (cmFEPairS_differentiable _ _ _ _ _ _ s))

#print axioms blockLambda_differentiable
