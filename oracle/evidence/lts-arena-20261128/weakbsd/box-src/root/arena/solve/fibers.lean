import Mathlib

/-- Rank 0 through ANY finite-to-one map into a finite set (an isogeny into a curve with finitely many
    points is exactly this): finite fibers + finite target => finitely many points => rank 0. -/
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

#print axioms rank_zero_of_finite_fibers
