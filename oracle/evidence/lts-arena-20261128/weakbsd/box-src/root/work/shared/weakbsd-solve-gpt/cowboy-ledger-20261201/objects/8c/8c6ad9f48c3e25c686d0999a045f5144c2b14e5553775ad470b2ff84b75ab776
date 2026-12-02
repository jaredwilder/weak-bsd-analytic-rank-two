import FormalConjectures.Millennium.BSD
/-! /solve#6 step 1: THE FROZEN CLOSE for the first rank-one curve E_5 : y^2 = x^3 - 25x, and its exact
reduction. The reduction is CLEAN; the close is OPEN at exactly two named gaps. -/
open WeierstrassCurve

def E5 : WeierstrassCurve.Affine ℚ := (⟨0, 0, 0, -25, 0⟩ : WeierstrassCurve ℚ).toAffine

/-- REDUCTION (general, any curve, any rank): an analytic continuation of the L-series, analytic at 1,
vanishing there to order exactly the rank, gives weak BSD. -/
theorem weakBSD_of_order_eq_rank (E : WeierstrassCurve.Affine ℚ) (r : ℕ)
    (hL : ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L ∧ AnalyticAt ℂ L 1 ∧
      analyticOrderAt L 1 = r)
    (hr : Module.finrank ℤ E.Point = r) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E := by
  obtain ⟨L, hc, ha, ho⟩ := hL
  refine ⟨L, hc, ?_⟩
  rw [ha.meromorphicOrderAt_eq, ho, hr]
  simp

/-- GAP A (analytic, the third session's lane): the L-series of E_5 continues and vanishes to order 1. -/
theorem E5_analytic_order_one :
    ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E5 L ∧ AnalyticAt ℂ L 1 ∧
      analyticOrderAt L 1 = (1 : ℕ) := by
  sorry

/-- GAP B (this session's lane): the rank of E_5 is exactly one
(lower bound: (-4,6) non-torsion via dbl_v2; upper bound: 2-descent to y^2 = x^3 + 100x). -/
theorem E5_rank_one : Module.finrank ℤ E5.Point = 1 := by
  sorry

/-- **THE CLOSE: weak BSD for y² = x³ − 25x** — OPEN exactly at GAP A and GAP B. -/
theorem E5_weakBSD : WeierstrassCurve.Affine.NumberField.WeakBSD E5 :=
  weakBSD_of_order_eq_rank E5 1 E5_analytic_order_one E5_rank_one

#print axioms weakBSD_of_order_eq_rank
#print axioms E5_weakBSD
