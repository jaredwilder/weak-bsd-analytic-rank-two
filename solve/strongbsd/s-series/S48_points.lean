    · have hind : ∃ P : Fin r → E.Point, LinearIndependent ℤ P := by
        rcases Nat.lt_or_ge r 2 with hr2 | hr2
        · -- r = 1: Gross-Zagier gives a Heegner point P with canonical height ĥ(P) = c·L'(E,1) ≠ 0;
          -- a point of nonzero height has infinite order, and one point of infinite order is
          -- ℤ-linearly independent
          have hr1' : r = 1 := by omega
          obtain ⟨P, hPinf⟩ : ∃ P : E.Point, addOrderOf P = 0 := ?heegner_infinite_order
          refine ⟨fun _ => P, ?_⟩
          -- one point of infinite order: c • P = 0 forces c = 0 (E(ℚ) has torsion, so argue by order)
          rw [linearIndependent_iff]
          intro l hl
          ext i
          have hsum : (l i) • P = 0 := by
            have := hl; rw [Finsupp.linearCombination_apply, Finsupp.sum] at this
            have hsub : l.support ⊆ {i} := fun j _ => Finset.mem_singleton.mpr (Subsingleton.elim
              (α := Fin r) (by rw [hr1']; infer_instance) j i)
            rwa [Finset.sum_subset hsub (fun j hj hj' => by simp [Finsupp.notMem_support_iff.mp hj']),
              Finset.sum_singleton] at this
          by_contra hne
          have hfin : IsOfFinAddOrder P := by
            rcases Int.natAbs_pos.mpr hne with hpos
            refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨(l i).natAbs, hpos, ?_⟩
            rcases Int.natAbs_eq (l i) with h | h <;> [rw [h] at hsum; rw [h] at hsum] <;> simpa using hsum
          exact (addOrderOf_eq_zero_iff.mp hPinf) hfin
        · -- r ≥ 2: r points of the Mordell-Weil lattice whose height pairing has nonzero
          -- determinant (regulator ≠ 0) are independent
          have hreg : Point.regulator E ≠ 0 := ?regulator_ne_zero
          exact ?basis_from_regulator
