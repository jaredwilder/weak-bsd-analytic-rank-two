
/-- The one-line class close: ANY curve W in short form with a finite x-list and 36a1's coefficients has weak BSD. -/
theorem weakBSD_of_C36_finite_x (W : WeierstrassCurve ℚ) (A B : ℚ) (hW : W = ⟨0, 0, 0, A, B⟩)
    (X : Finset ℚ) (hX : ∀ x y : ℚ, y ^ 2 = x ^ 3 + A * x + B → x ∈ X)
    (hL : ∀ n : ℕ, W.LFunction n = C36Q.LFunction n) :
    WeierstrassCurve.Affine.NumberField.WeakBSD W.toAffine := by
  subst hW
  exact weakBSD_of_C36_class _ (rank_zero_of_finite_x A B X hX) hL

/-- Positive control: 36a3's rank 0 re-derived from its x-list alone. -/
theorem C15_rank_zero_via_x :
    Module.finrank ℤ (⟨0, 0, 0, -15, 22⟩ : WeierstrassCurve ℚ).toAffine.Point = 0 :=
  rank_zero_of_finite_x (-15) 22 {2, 3, -1} (fun x y h => by
    rcases C15_rat_x x y (by linear_combination h) with rfl | rfl | rfl <;> simp)

#print axioms weakBSD_of_C36_finite_x
#print axioms C15_rank_zero_via_x
