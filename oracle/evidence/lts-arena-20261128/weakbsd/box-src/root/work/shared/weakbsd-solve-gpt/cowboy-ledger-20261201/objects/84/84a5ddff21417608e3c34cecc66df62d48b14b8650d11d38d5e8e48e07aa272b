
theorem rank_zero_of_finite_fibers (W : WeierstrassCurve ℚ) (S : Type) [Finite S]
    (g : W.toAffine.Point → S) (hg : ∀ s, (g ⁻¹' {s}).Finite) :
    Module.finrank ℤ W.toAffine.Point = 0 := by
  haveI : Finite W.toAffine.Point := by
    have h : (Set.univ : Set W.toAffine.Point) = ⋃ s, g ⁻¹' {s} := by
      ext P; simp
    exact Set.finite_univ_iff.mp (h ▸ Set.finite_iUnion hg)
  apply Module.finrank_eq_zero_of_rank_eq_zero
  rw [rank_eq_zero_iff]
  intro P
  refine ⟨(addOrderOf P : ℤ), ?_, ?_⟩
  · exact_mod_cast (addOrderOf_pos P).ne'
  · rw [natCast_zsmul]; exact addOrderOf_nsmul_eq_zero P

/-- Class close through an isogeny-shaped map: any W with a finite-fibered map into a curve W'
    with finitely many points, and 36a1's L-coefficients, satisfies weak BSD. -/
theorem weakBSD_of_C36_fibers (W W' : WeierstrassCurve ℚ) [Finite W'.toAffine.Point]
    (g : W.toAffine.Point → W'.toAffine.Point) (hg : ∀ s, (g ⁻¹' {s}).Finite)
    (hL : ∀ n : ℕ, W.LFunction n = C36Q.LFunction n) :
    WeierstrassCurve.Affine.NumberField.WeakBSD W.toAffine :=
  weakBSD_of_C36_class W (rank_zero_of_finite_fibers W _ g hg) hL

#print axioms weakBSD_of_C36_fibers
