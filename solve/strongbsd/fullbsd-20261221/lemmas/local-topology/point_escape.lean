open scoped Classical in
/-- On an infinite point group, every `Q` has an escape point `R`: `R ≠ Q` and `Q + R ≠ Q - R` (i.e. `2R ≠ 0`). -/
theorem point_escape {K : Type*} [Field K] (W : WeierstrassCurve.Projective K) [W.IsElliptic]
    [Infinite W.Point] (Q : W.Point) : ∃ R : W.Point, R ≠ Q ∧ Q + R ≠ Q - R := by
  by_contra hno
  push_neg at hno
  -- every R ≠ Q is 2-torsion
  have h2 : ∀ R : W.Point, R ≠ Q → (2 : ℤ) • R = 0 := fun R hR => by
    have h := hno R hR
    have hR' : Q + R = Q + -R := by rw [h, sub_eq_add_neg]
    have hneg : R = -R := add_left_cancel hR'
    rw [two_zsmul]
    nth_rewrite 2 [hneg]
    exact add_neg_cancel R
  -- E[2] is finite (TauCeti, transported along the projective/affine equivalence)
  haveI : Finite (AddSubgroup.torsionBy W.Point 2) := by
    haveI hA := WeierstrassCurve.finite_torsionBy (W := (W : WeierstrassCurve K)) (n := 2) two_ne_zero
    let e := WeierstrassCurve.Projective.Point.toAffineAddEquiv W
    exact Finite.of_injective
      (fun x : AddSubgroup.torsionBy W.Point 2 =>
        (⟨e x, by
          rw [AddSubgroup.mem_torsionBy_iff, ← map_zsmul, (AddSubgroup.mem_torsionBy_iff _ _).mp x.2, map_zero]⟩ :
          AddSubgroup.torsionBy W.toAffine.Point 2))
      fun x y hxy => Subtype.ext (e.injective (congrArg Subtype.val hxy))
  -- so E = {Q} ∪ E[2] is finite: contradiction
  have hfin : (Set.univ : Set W.Point).Finite := by
    refine ((Set.toFinite (AddSubgroup.torsionBy W.Point 2 : Set W.Point)).insert Q).subset fun R _ => ?_
    by_cases hRQ : R = Q
    · exact Or.inl hRQ
    · exact Or.inr ((AddSubgroup.mem_torsionBy_iff _ _).mpr (h2 R hRQ))
  exact Set.infinite_univ hfin
