import E761Rank
import E761MW
import B1Fam

/-! E761 : y^2 = x^3 - 761^2 x has Mordell-Weil rank exactly 2 (port of the CLEAN E41 proof,
/solve 2026-12-02, Claude Opus 5.5). Lower bound: R2n761.rank_ge_two (two independent points);
upper bound: R2D761.descent_bound (|E/2E| <= 16) + full 2-torsion; Mordell-Weil: R2D761.E761_MordellWeil. -/

namespace R2n761
open WeierstrassCurve WeierstrassCurve.Affine

theorem two_tors_some {x : ℚ} (h : E.Nonsingular x 0) : (2 : ℤ) • (Point.some x 0 h : E.Point) = 0 := by
  rw [two_zsmul]
  exact Point.add_of_Y_eq rfl (by rw [negY_eq, neg_zero])

theorem two_torsion_card : ∃ T2 : Finset E.Point, T2.card = 4 ∧ ∀ t ∈ T2, (2 : ℤ) • t = 0 := by
  classical
  refine ⟨{0, Point.some 0 0 h0, Point.some 761 0 h1, Point.some (-761) 0 h2}, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair]
    all_goals (try simp [Point.some.injEq])
    all_goals (try norm_num)
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact zsmul_zero 2
    · exact two_tors_some h0
    · exact two_tors_some h1
    · exact two_tors_some h2

theorem rank_eq_two_of_descent [Module.Finite ℤ E.Point]
    (h16 : Nat.card (E.Point ⧸ (zsmulAddGroupHom (α := E.Point) 2).range) ≤ 16) :
    Module.finrank ℤ E.Point = 2 := by
  obtain ⟨T2, hc, ht⟩ := two_torsion_card
  have h1 := B1.two_pow_finrank_mul_card_le E.Point T2 ht
  rw [hc] at h1
  have h2 := h1.trans h16
  have hge := rank_ge_two
  by_contra hr
  have h3 : 3 ≤ Module.finrank ℤ E.Point := by omega
  have : 2 ^ 3 ≤ 2 ^ Module.finrank ℤ E.Point := Nat.pow_le_pow_right (by norm_num) h3
  omega

/-- **E761 has rank exactly 2** (Mordell-Weil proved, no instance hypothesis). -/
theorem rank_eq_two : @Module.finrank ℤ E.Point _ _ _ = 2 := by
  haveI : Module.Finite ℤ E.Point := R2D761.E761_MordellWeil
  have hD : Nat.card (E.Point ⧸ (zsmulAddGroupHom (α := E.Point) 2).range) ≤ 16 := by
    have hsame : R2D761.E761 = E := rfl
    convert R2D761.descent_bound <;> exact hsame.symm
  exact rank_eq_two_of_descent hD

end R2n761

#print axioms R2n761.rank_eq_two
