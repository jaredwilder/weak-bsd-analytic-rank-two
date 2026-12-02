import Mathlib
/-! GENERAL rank-positivity link (any rational curve, the hpos input of ga36): one point of infinite order in a
finitely generated Mordell-Weil group forces rank >= 1. Feeds the triangle family n = t(t^2-1) and E5 alike. -/

theorem one_le_rank_of_nontorsion (E : WeierstrassCurve.Affine ℚ) [Module.Finite ℤ E.Point]
    (P : E.Point) (hP : ∀ n : ℤ, n ≠ 0 → n • P ≠ 0) :
    1 ≤ Module.finrank ℤ E.Point := by
  by_contra h
  push_neg at h
  have h0 : Module.finrank ℤ E.Point = 0 := by omega
  rw [Module.finrank_eq_zero_iff] at h0
  obtain ⟨a, ha0, ha⟩ := h0 P
  exact hP a ha0 ha

#print axioms one_le_rank_of_nontorsion
