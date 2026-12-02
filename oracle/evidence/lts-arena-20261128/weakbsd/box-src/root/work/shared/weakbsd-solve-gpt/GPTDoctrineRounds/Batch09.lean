import GPTConsolidatedNormalization

/-! Consolidated proof-search batch. -/
open Complex Filter
open scoped Topology
set_option maxHeartbeats 30000
set_option maxRecDepth 1000

/- Round 9 -/
namespace GPTDoctrineRound09
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  apply GPTConsolidated.whole_from_parity_four_test GPTConsolidatedDirect.finite_generation_all
  all_goals first | exact? | (trace_state; fail "unclosed obligation")
#print axioms whole_target
end GPTDoctrineRound09

/- Round 10 -/
namespace GPTDoctrineRound10
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  apply GPTConsolidated.whole_from_small_sha_two GPTConsolidatedDirect.finite_generation_all
  all_goals first | exact? | (trace_state; fail "unclosed obligation")
#print axioms whole_target
end GPTDoctrineRound10

/- Round 11 -/
namespace GPTDoctrineRound11
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  have h3 : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1.H3 := by
    first | exact? | (trace_state; fail "unclosed obligation")
  apply (GPTConsolidatedEquiv.weakBSD_iff_stabilization GPTConsolidatedDirect.finite_generation_all h3).mpr
  first | exact? | (trace_state; fail "unclosed obligation")
#print axioms whole_target
end GPTDoctrineRound11

/- Round 12 -/
namespace GPTDoctrineRound12
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  apply GPTConsolidatedFinal.whole_from_modularity_rank
  all_goals first | exact? | (trace_state; fail "unclosed obligation")
#print axioms whole_target
end GPTDoctrineRound12

/- Round 13 -/
namespace GPTDoctrineRound13
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  have hs : WeierstrassCurve.Affine.NumberField.StrongBSD E := by
    first | exact? | (trace_state; fail "unclosed obligation")
  exact hs.weakBSD
#print axioms whole_target
end GPTDoctrineRound13

/- Round 14 -/
namespace GPTDoctrineRound14
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  have hj : ∃ L : ℂ → ℂ, HasseWeil.HasAnalyticContinuation E L ∧
      (∀ j : ℕ, j < Module.finrank ℤ E.Point → iteratedDeriv j L 1 = 0) ∧
      iteratedDeriv (Module.finrank ℤ E.Point) L 1 ≠ 0 := by
    first | exact? | (trace_state; fail "unclosed obligation")
  obtain ⟨L,hL,hl,hn⟩ := hj
  exact GPTWeakBSD.close_from_jet E L hL hl hn
#print axioms whole_target
end GPTDoctrineRound14

/- Round 15 -/
namespace GPTDoctrineRound15
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  have hc : ∃ L : ℂ → ℂ, HasseWeil.HasAnalyticContinuation E L := by
    first | exact? | (trace_state; fail "unclosed obligation")
  obtain ⟨L,hL⟩ := hc
  apply GPTWeakBSD.close_from_jet E L hL
  all_goals first | exact? | (trace_state; fail "unclosed obligation")
#print axioms whole_target
end GPTDoctrineRound15
