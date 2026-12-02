
/-- Rank 0 from ANY injection of the rational points into a finite set (the shape every class rank proof takes). -/
theorem rank_zero_of_injective (W : WeierstrassCurve ℚ) (S : Type) [Finite S]
    (g : W.toAffine.Point → S) (hg : Function.Injective g) :
    Module.finrank ℤ W.toAffine.Point = 0 := by
  haveI : Finite W.toAffine.Point := Finite.of_injective g hg
  apply Module.finrank_eq_zero_of_rank_eq_zero
  rw [rank_eq_zero_iff]
  intro P
  refine ⟨(addOrderOf P : ℤ), ?_, ?_⟩
  · exact_mod_cast (addOrderOf_pos P).ne'
  · rw [natCast_zsmul]; exact addOrderOf_nsmul_eq_zero P

/-- Class close from an injection into a finite set + equal L-coefficients with 36a1. -/
theorem weakBSD_of_C36_inj (W : WeierstrassCurve ℚ) (S : Type) [Finite S]
    (g : W.toAffine.Point → S) (hg : Function.Injective g)
    (hL : ∀ n : ℕ, W.LFunction n = C36Q.LFunction n) :
    WeierstrassCurve.Affine.NumberField.WeakBSD W.toAffine :=
  weakBSD_of_isogenous_to_C36 W hL (by rw [rank_zero_of_injective W S g hg, C36R.rank_zero])

#print axioms weakBSD_of_C36_inj
