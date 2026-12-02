
/-- THE FROZEN TARGET v4: weak BSD for y^2 = x^3 - 9x, with L = Lam9 · G9 made explicit.
    Rank 0 CLEAN, normalization CLEAN, G9(1) ≠ 0 CLEAN. OPEN at exactly GAP′: Lam9 1 ≠ 0
    (= Σ W9_i ∫ blkK_i, positive once the weighted twisted kernel is positive: weighted_integral_pos). -/
theorem E9_weakBSD_v4 (W : WeierstrassCurve ℚ) (hW : W = ⟨0, 0, 0, -9, 0⟩) :
    WeierstrassCurve.Affine.NumberField.WeakBSD W.toAffine := by
  subst hW
  have hm : ∀ s : ℂ, 3 / 2 < s.re →
      E9L.Lam9 s * E9L.G9 s = (⟨0, 0, 0, -9, 0⟩ : WeierstrassCurve ℚ).toAffine.LSeries s := by
    intro s hs
    rw [E9L.E9_hB hs]
    first
      | exact E9L.E9_LSeries_eq s
      | exact (E9L.E9_LSeries_eq s).symm
  have hG : E9L.G9 1 ≠ 0 := by
    unfold E9L.G9
    exact mul_ne_zero (by norm_num) (Gnorm_one_ne_zero _)
  have hLam : E9L.Lam9 1 ≠ 0 := by
    -- GAP′: the 18-block χ12 kernel Σ W9_i blkK_i is positive on (0,∞) (numerically: e^{2πy} f(iy) ≥ 1
    -- on [1/√288, 3]; FE covers the rest), then weighted_integral_pos.
    sorry
  exact weakBSD_of_entire_ne' _ (fun s => E9L.Lam9 s * E9L.G9 s)
    (E9L.Lam9_differentiable.mul E9L.G9_differentiable) hm (mul_ne_zero hLam hG) E9.E9_rank_zero

#print axioms E9_weakBSD_v4
