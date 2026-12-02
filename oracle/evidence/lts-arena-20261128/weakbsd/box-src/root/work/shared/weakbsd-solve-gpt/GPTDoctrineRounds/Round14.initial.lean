import GPTConsolidatedFinalCore
open Complex Filter
open scoped Topology
set_option maxHeartbeats 120000
set_option maxRecDepth 1200
/-! SOLVE step 12, THINK BIGGER: central Taylor jet. -/
#print axioms GPTWeakBSD.close_from_jet
namespace GPTDoctrineRound
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  have hj : ∃ L : ℂ → ℂ, HasseWeil.HasAnalyticContinuation E L ∧
      (∀ j : ℕ, j < Module.finrank ℤ E.Point → iteratedDeriv j L 1 = 0) ∧
      iteratedDeriv (Module.finrank ℤ E.Point) L 1 ≠ 0 := by
    first | solve_by_elim | exact? | aesop | (trace_state; fail "unclosed obligation")
  obtain ⟨L,hL,hl,hn⟩ := hj
  exact GPTWeakBSD.close_from_jet E L hL hl hn
#print axioms whole_target
end GPTDoctrineRound
