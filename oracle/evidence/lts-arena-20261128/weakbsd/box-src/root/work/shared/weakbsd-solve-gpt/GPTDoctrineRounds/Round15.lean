import GPTConsolidatedNormalization
open Complex Filter
open scoped Topology
set_option maxHeartbeats 30000
set_option maxRecDepth 1200
/-! SOLVE step 13, KBK 1/3: continuation separated from central vanishing. -/
#print axioms GPTConsolidatedFinal.continuation_from_matching_forms
#print axioms GPTWeakBSD.close_from_jet
namespace GPTDoctrineRound
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  have hc : ∃ L : ℂ → ℂ, HasseWeil.HasAnalyticContinuation E L := by
    first | exact? | (trace_state; fail "unclosed obligation")
  obtain ⟨L,hL⟩ := hc
  apply GPTWeakBSD.close_from_jet E L hL
  all_goals first | exact? | (trace_state; fail "unclosed obligation")
#print axioms whole_target
end GPTDoctrineRound
