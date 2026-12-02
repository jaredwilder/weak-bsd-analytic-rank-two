import GPTConsolidatedFinalCore
open Complex Filter
open scoped Topology
set_option maxHeartbeats 120000
set_option maxRecDepth 1200
/-! SOLVE step 19, KBK 4/5: compare at one finite-level descent count. -/
#print axioms GPTConsolidatedDirect.whole_iff_direct_descent_law
#print axioms GPTConsolidatedDirect.free_descent_card
namespace GPTDoctrineRound
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  haveI := GPTConsolidatedDirect.finite_generation_all E
  have h : ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L ∧
      meromorphicOrderAt L 1 = Module.finrank ℤ E.Point := by
    first | solve_by_elim | exact? | aesop | (trace_state; fail "unclosed obligation")
  exact h
#print axioms whole_target
end GPTDoctrineRound
