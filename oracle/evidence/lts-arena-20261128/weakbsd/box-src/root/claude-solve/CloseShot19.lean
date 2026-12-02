import Mathlib
import FormalConjectures.Millennium.BSD

/-! /solve step 19: THE FROZEN TARGET `Rat.weakBSD` refired. Proof work: order at 1 is continuation-independent
(proved), so the frozen statement is exactly GAP-HW (FC upstream sorry: modularity continuation) + GAP-ORDER. -/

open HasseWeil Filter Topology

namespace CloseShot19

theorem order_indep {K : Type*} [Field K] [NumberField K] {E : WeierstrassCurve K} {L L' : ℂ → ℂ}
    (hL : HasMeromorphicContinuation E L) (hL' : HasMeromorphicContinuation E L') :
    meromorphicOrderAt L 1 = meromorphicOrderAt L' 1 :=
  meromorphicOrderAt_congr (hL.unique hL' 1)

theorem weakBSD_iff_of_continuation {K : Type*} [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) {L : ℂ → ℂ} (hL : HasMeromorphicContinuation E L) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E ↔
      meromorphicOrderAt L 1 = Module.finrank ℤ E.Point := by
  constructor
  · rintro ⟨L', hL', ho⟩
    rw [order_indep hL hL', ho]
  · intro h
    exact ⟨L, hL, h⟩

/-- **THE FROZEN TARGET** `Rat.weakBSD`: OPEN at exactly GAP-ORDER (analytic order = rank); the continuation
is FormalConjectures' own `exists_hasAnalyticContinuation_rat` (sorried upstream). -/
theorem close : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  obtain ⟨L, hL⟩ := HasseWeil.exists_hasAnalyticContinuation_rat (E := E)
  rw [weakBSD_iff_of_continuation E hL.hasMeromorphicContinuation, (hL.1 1).meromorphicOrderAt_eq]
  have gap_order : analyticOrderAt L 1 = (Module.finrank ℤ E.Point : ℕ∞) := by
    sorry
  rw [gap_order]
  rfl

end CloseShot19

#print axioms CloseShot19.close
