

/-! /solve#6 step 2: THE CLOSE for E_5, re-fired on the new lower bound. OPEN at exactly two gaps. -/
theorem weakBSD_of_order_eq_rank' (E : WeierstrassCurve.Affine ℚ) (r : ℕ)
    (hL : ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L ∧ AnalyticAt ℂ L 1 ∧
      analyticOrderAt L 1 = r)
    (hr : Module.finrank ℤ E.Point = r) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E := by
  obtain ⟨L, hc, ha, ho⟩ := hL
  refine ⟨L, hc, ?_⟩
  rw [ha.meromorphicOrderAt_eq, ho, hr]
  simp

/-- GAP B (remaining half): 2-descent along y² = x³ − 25x → y² = x³ + 100x gives rank ≤ 1. -/
theorem E5_rank_le_one : Module.finrank ℤ E5R.E.Point ≤ 1 := by
  sorry

/-- rank exactly one: lower half CLEAN (E5R.rank_pos), upper half = E5_rank_le_one. -/
theorem E5_rank_one' : Module.finrank ℤ E5R.E.Point = 1 :=
  le_antisymm E5_rank_le_one E5R.rank_pos

/-- GAP A (analytic lane). -/
theorem E5_analytic_order_one' :
    ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E5R.E L ∧ AnalyticAt ℂ L 1 ∧
      analyticOrderAt L 1 = (1 : ℕ) := by
  sorry

/-- **THE CLOSE: weak BSD for y² = x³ − 25x (rank 1)** — OPEN exactly at GAP A and E5_rank_le_one. -/
theorem E5_weakBSD' : WeierstrassCurve.Affine.NumberField.WeakBSD E5R.E :=
  weakBSD_of_order_eq_rank' E5R.E 1 E5_analytic_order_one' E5_rank_one'

#print axioms E5R.rank_pos
#print axioms E5_weakBSD'
