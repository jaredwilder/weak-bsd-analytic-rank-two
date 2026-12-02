import Mathlib
import FormalConjectures.Millennium.BSD

/-!
# /solve step 8 shot AT THE FROZEN TARGET `WeierstrassCurve.Affine.Rat.weakBSD` (Claude Opus 5.5)

Proof work: (1) the order at s = 1 is the same for EVERY meromorphic continuation (general, proved),
so GAP-ORDER is well-posed for any curve; (2) the close of the frozen statement, reduced to exactly
two honest gaps: GAP-HW (continuation, the FC file's own `exists_hasAnalyticContinuation_rat`,
which is sorried upstream) and GAP-ORDER (ord_{s=1} = rank). Rank 0/1 curves E5..E61, E32, 36a and
the rank-2 curve E34 (rank side CLEAN, E34_rank_eq_two) discharge GAP-ORDER instance by instance.
-/

open HasseWeil Filter Topology

namespace CloseShot

/-- **The order at 1 does not depend on the continuation** (any curve, any number field). -/
theorem order_indep {K : Type*} [Field K] [NumberField K] {E : WeierstrassCurve K} {L L' : ℂ → ℂ}
    (hL : HasMeromorphicContinuation E L) (hL' : HasMeromorphicContinuation E L') :
    meromorphicOrderAt L 1 = meromorphicOrderAt L' 1 :=
  meromorphicOrderAt_congr (hL.unique hL' 1)

/-- WeakBSD for E is equivalent to GAP-ORDER for ONE (hence every) continuation. -/
theorem weakBSD_iff_of_continuation {K : Type*} [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) {L : ℂ → ℂ} (hL : HasMeromorphicContinuation E L) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E ↔
      meromorphicOrderAt L 1 = Module.finrank ℤ E.Point := by
  constructor
  · rintro ⟨L', hL', ho⟩
    rw [order_indep hL hL', ho]
  · intro h
    exact ⟨L, hL, h⟩

/-- **THE CLOSE of the frozen statement**: OPEN at exactly GAP-HW (upstream sorry) and GAP-ORDER. -/
theorem close : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  obtain ⟨L, hL⟩ := HasseWeil.exists_hasAnalyticContinuation_rat (E := E)
  rw [weakBSD_iff_of_continuation E hL.hasMeromorphicContinuation,
    (hL.1 1).meromorphicOrderAt_eq]
  -- GAP-ORDER: the analytic order of the modular L-function at s = 1 equals the Mordell-Weil rank.
  have gap_order : analyticOrderAt L 1 = (Module.finrank ℤ E.Point : ℕ∞) := by
    sorry
  rw [gap_order]
  rfl

end CloseShot

#print axioms CloseShot.order_indep
#print axioms CloseShot.weakBSD_iff_of_continuation
#print axioms CloseShot.close
