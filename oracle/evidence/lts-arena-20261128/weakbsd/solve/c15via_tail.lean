
/-- y^2 = x^3 - 15x + 22 through the general x-list close: weak BSD from its x-list {2,3,-1} and any
    coefficient match with 36a1 (supplied CLEAN in class36_close2 as C15_LFunction_eq). -/
theorem C15_weakBSD_via_x (W : WeierstrassCurve ℚ) (hW : W = ⟨0, 0, 0, -15, 22⟩)
    (hL : ∀ n : ℕ, W.LFunction n = C36Q.LFunction n) :
    WeierstrassCurve.Affine.NumberField.WeakBSD W.toAffine :=
  weakBSD_of_C36_finite_x W (-15) 22 hW {2, 3, -1} (fun x y h => by
    rcases C15_rat_x x y (by linear_combination h) with rfl | rfl | rfl <;> simp) hL

#print axioms C15_weakBSD_via_x
