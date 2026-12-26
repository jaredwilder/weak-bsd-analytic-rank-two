namespace FullBSDQ.LC

/-- LC13: a complex-differentiable function that is real-valued on a real neighbourhood of s has a real derivative
there, and its real part is differentiable along the real line with that derivative. This carries the complex
period equation of the torus coordinate to a real one. -/
theorem real_branch (g : ℂ → ℂ) (g' : ℂ) (s : ℝ) (hg : HasDerivAt g g' (s : ℂ))
    (hreal : ∀ᶠ t : ℝ in nhds s, (g (t : ℂ)).im = 0) :
    HasDerivAt (fun t : ℝ => (g (t : ℂ)).re) g'.re s ∧ g'.im = 0 := by
  refine ⟨hg.real_of_complex, ?_⟩
  have h1 : HasDerivAt (fun t : ℝ => g (t : ℂ)) g' s := hg.comp_ofReal
  have h2 : HasDerivAt (fun t : ℝ => (g (t : ℂ)).im) g'.im s := by
    have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s h1
    exact h
  have h3 : HasDerivAt (fun t : ℝ => (g (t : ℂ)).im) 0 s :=
    (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hreal
  exact h2.unique h3

end FullBSDQ.LC

#print axioms FullBSDQ.LC.real_branch
