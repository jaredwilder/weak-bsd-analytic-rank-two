
/-- The 32a class close from an x-list: ANY short-form W with a finite x-list and 32a's coefficients has weak BSD. -/
theorem weakBSD_of_E32_finite_x (W : WeierstrassCurve ℚ) (A B : ℚ) (hW : W = ⟨0, 0, 0, A, B⟩)
    (X : Finset ℚ) (hX : ∀ x y : ℚ, y ^ 2 = x ^ 3 + A * x + B → x ∈ X)
    (hL : ∀ n : ℕ, W.LFunction n = E32Q.LFunction n) :
    WeierstrassCurve.Affine.NumberField.WeakBSD W.toAffine := by
  subst hW
  exact weakBSD_of_isogenous_to_E32 _ hL (by rw [rank_zero_of_finite_x A B X hX, E32R.rank_zero])

#print axioms weakBSD_of_E32_finite_x
