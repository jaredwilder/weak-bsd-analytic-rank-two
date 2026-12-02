import Mathlib

open WeierstrassCurve WeierstrassCurve.Affine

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

/-- Rank 0 for ANY short Weierstrass curve from a finite list of x-coordinates alone
    (the y's come free: at most two per x, told apart by sign). -/
theorem rank_zero_of_finite_x (A B : ℚ) (X : Finset ℚ)
    (hX : ∀ x y : ℚ, y ^ 2 = x ^ 3 + A * x + B → x ∈ X) :
    Module.finrank ℤ (⟨0, 0, 0, A, B⟩ : WeierstrassCurve ℚ).toAffine.Point = 0 := by
  classical
  let g : (⟨0, 0, 0, A, B⟩ : WeierstrassCurve ℚ).toAffine.Point → Option ({x // x ∈ X} × Bool) :=
    fun P => match P with
    | .zero => none
    | @Point.some _ _ _ x y h => some (⟨x, hX x y (by
        have he := (WeierstrassCurve.Affine.equation_iff _ _).1 h.1
        simp at he; linear_combination he)⟩, decide (0 ≤ y))
  refine rank_zero_of_finite_fibers _ _ g (fun s => ?_)
  apply Set.Subsingleton.finite
  intro P hP Q hQ
  have hPQ : g P = g Q := (Set.mem_singleton_iff.1 hP).trans (Set.mem_singleton_iff.1 hQ).symm
  rcases P with _ | ⟨x, y, h⟩ <;> rcases Q with _ | ⟨x', y', h'⟩
  · rfl
  · simp [g] at hPQ
  · simp [g] at hPQ
  · simp only [g, Option.some.injEq, Prod.mk.injEq, Subtype.mk.injEq, decide_eq_decide] at hPQ
    obtain ⟨rfl, hb⟩ := hPQ
    have e1 := (WeierstrassCurve.Affine.equation_iff _ _).1 h.1
    have e2 := (WeierstrassCurve.Affine.equation_iff _ _).1 h'.1
    simp at e1 e2
    have hsq : y ^ 2 = y' ^ 2 := by linear_combination e1 - e2
    have hyy : y = y' := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h1 | h1
      · exact h1
      · by_cases hy : 0 ≤ y
        · have := hb.1 hy; linarith
        · have : ¬ 0 ≤ y' := fun h2 => hy (hb.2 h2)
          exfalso; linarith
    subst hyy
    rfl

#print axioms rank_zero_of_finite_x
