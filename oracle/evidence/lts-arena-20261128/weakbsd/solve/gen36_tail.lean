
/-- Toward the close of the 36a isogeny class: any curve with finitely many rational points has rank 0. -/
theorem rank_zero_of_finite' (W : WeierstrassCurve ℚ) [Finite W.toAffine.Point] :
    Module.finrank ℤ W.toAffine.Point = 0 := by
  apply Module.finrank_eq_zero_of_rank_eq_zero
  rw [rank_eq_zero_iff]
  intro P
  refine ⟨(addOrderOf P : ℤ), ?_, ?_⟩
  · exact_mod_cast (addOrderOf_pos P).ne'
  · rw [natCast_zsmul]; exact addOrderOf_nsmul_eq_zero P

/-- THE CLOSE, general form: a curve in the 36a class (finite points, L-coefficients of 36a1) satisfies weak BSD. -/
theorem weakBSD_of_C36_class_finite (W : WeierstrassCurve ℚ) [Finite W.toAffine.Point]
    (hL : ∀ n : ℕ, W.LFunction n = C36Q.LFunction n) :
    WeierstrassCurve.Affine.NumberField.WeakBSD W.toAffine :=
  weakBSD_of_C36_class W (rank_zero_of_finite' W) hL

#print axioms weakBSD_of_C36_class_finite
