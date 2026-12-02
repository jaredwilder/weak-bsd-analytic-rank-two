"""Emit E{p}MW.lean (port of mw41/E41MW.lean) and E{p}Close.lean (rank = 2, no instance hypothesis).
Usage (cwd = gapiso): python rankfam/port_mw_close.py p"""
import re
import sys

p = int(sys.argv[1])
mw = open("mw41/E41MW.lean", encoding="utf-8").read()
mw = mw.replace("R2D41", f"R2D{p}").replace("E41", f"E{p}").replace("e41_", f"e{p}_").replace("hE41", f"hE{p}")
mw = re.sub(r"(?<![\w.])1681(?![\w.])", str(p * p), mw)
open(f"rankfam/E{p}MW.lean", "w", encoding="utf-8").write(mw)

close = f"""import E{p}Rank
import E{p}MW
import B1Fam

/-! E{p} : y^2 = x^3 - {p}^2 x has Mordell-Weil rank exactly 2 (port of the CLEAN E41 proof,
/solve 2026-12-02, Claude Opus 5.5). Lower bound: R2n{p}.rank_ge_two (two independent points);
upper bound: R2D{p}.descent_bound (|E/2E| <= 16) + full 2-torsion; Mordell-Weil: R2D{p}.E{p}_MordellWeil. -/

namespace R2n{p}
open WeierstrassCurve WeierstrassCurve.Affine

theorem two_tors_some {{x : ℚ}} (h : E.Nonsingular x 0) : (2 : ℤ) • (Point.some x 0 h : E.Point) = 0 := by
  rw [two_zsmul]
  exact Point.add_of_Y_eq rfl (by rw [negY_eq, neg_zero])

theorem two_torsion_card : ∃ T2 : Finset E.Point, T2.card = 4 ∧ ∀ t ∈ T2, (2 : ℤ) • t = 0 := by
  classical
  refine ⟨{{0, Point.some 0 0 h0, Point.some {p} 0 h1, Point.some (-{p}) 0 h2}}, ?_, ?_⟩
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

/-- **E{p} has rank exactly 2** (Mordell-Weil proved, no instance hypothesis). -/
theorem rank_eq_two : @Module.finrank ℤ E.Point _ _ _ = 2 := by
  haveI : Module.Finite ℤ E.Point := R2D{p}.E{p}_MordellWeil
  have hD : Nat.card (E.Point ⧸ (zsmulAddGroupHom (α := E.Point) 2).range) ≤ 16 := by
    have hsame : R2D{p}.E{p} = E := rfl
    convert R2D{p}.descent_bound <;> exact hsame.symm
  exact rank_eq_two_of_descent hD

end R2n{p}

#print axioms R2n{p}.rank_eq_two
"""
open(f"rankfam/E{p}Close.lean", "w", encoding="utf-8").write(close)
print("wrote", f"rankfam/E{p}MW.lean", f"rankfam/E{p}Close.lean")
