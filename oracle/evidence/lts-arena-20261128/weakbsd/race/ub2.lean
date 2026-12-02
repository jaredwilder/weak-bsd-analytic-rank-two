import FormalConjectures.Millennium.BSD
/-! /solve#5 step 2 (/thinkbigger): the universal target reduced, at EVERY rank, to
continuation + analytic order = rank (the rank-0 shot ub1 was the weak move). -/

theorem weakBSD_of_analytic_order (E : WeierstrassCurve.Affine ℚ) (L : ℂ → ℂ)
    (hL : HasseWeil.HasMeromorphicContinuation E L) (ha : AnalyticAt ℂ L 1)
    (hord : analyticOrderAt L 1 = (Module.finrank ℤ E.Point : ℕ∞)) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E := by
  refine ⟨L, hL, ?_⟩
  rw [ha.meromorphicOrderAt_eq, hord]
  simp

#print axioms weakBSD_of_analytic_order
