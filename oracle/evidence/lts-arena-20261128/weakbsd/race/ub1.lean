import FormalConjectures.Millennium.BSD
/-! /solve#5 step 1 (/impossible): the UNIVERSAL target, attacked by rank class. Rank-0 reduction for EVERY
curve over ℚ: rank 0 + a continuation analytic and nonzero at 1 ⇒ WeakBSD. (The E32 pipeline is one instance.) -/
open WeierstrassCurve.Affine

theorem weakBSD_of_rank_zero (E : WeierstrassCurve.Affine ℚ)
    (hr : Module.finrank ℤ E.Point = 0) (L : ℂ → ℂ)
    (hL : HasseWeil.HasMeromorphicContinuation E L) (ha : AnalyticAt ℂ L 1) (h1 : L 1 ≠ 0) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E := by
  refine ⟨L, hL, ?_⟩
  rw [hr]
  first
  | exact (meromorphicOrderAt_eq_zero_iff ha.meromorphicAt).mpr h1
  | (rw [ha.meromorphicOrderAt_eq]; simp [ha.analyticOrderAt_eq_zero.mpr h1])

#print axioms weakBSD_of_rank_zero
