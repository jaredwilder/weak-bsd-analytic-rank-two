import GPTConsolidatedNormalization

/-! Consolidated proof-search batch. -/
open Complex Filter
open scoped Topology
set_option maxHeartbeats 30000
set_option maxRecDepth 1000

/- Round 23 -/
namespace GPTDoctrineRound23
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  apply GPTConsolidatedAnalytic.whole_from_modularity_and_rank GPTConsolidatedFinal.absolute_convergence_all
  all_goals first | exact? | (trace_state; fail "unclosed obligation")
#print axioms whole_target
end GPTDoctrineRound23

/- Round 24 -/
namespace GPTDoctrineRound24
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  have h : ∃ (L : ℂ → ℂ) (r : ℕ) (v : Fin r → E.Point),
      HasseWeil.HasMeromorphicContinuation E L ∧ meromorphicOrderAt L 1 = r ∧
      LinearIndependent ℤ v ∧ Finite (E.Point ⧸ Submodule.span ℤ (Set.range v)) := by
    first | exact? | (trace_state; fail "unclosed obligation")
  obtain ⟨L,r,v,hL,ha,hv,hf⟩ := h
  exact ⟨L,hL,ha.trans (by rw [GPTConsolidated.finite_index_basis_rank E.Point r v hv hf])⟩
#print axioms whole_target
end GPTDoctrineRound24

/- Round 25 -/
namespace GPTDoctrineRound25
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  have h : ∃ (L : ℂ → ℂ) (a : ℕ), HasseWeil.HasMeromorphicContinuation E L ∧
      meromorphicOrderAt L 1 = a ∧ Module.finrank ℤ E.Point % 2 = a % 2 ∧
      Module.finrank ℤ E.Point ≤ a+1 ∧ a ≤ Module.finrank ℤ E.Point+1 := by
    first | exact? | (trace_state; fail "unclosed obligation")
  obtain ⟨L,a,hL,ha,hp,h1,h2⟩ := h
  have he := GPTConsolidated.parity_squeeze hp h1 h2
  exact ⟨L,hL,ha.trans (by rw [he])⟩
#print axioms whole_target
end GPTDoctrineRound25

/- Round 26 -/
namespace GPTDoctrineRound26
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  haveI := GPTConsolidatedDirect.finite_generation_all E
  have h : ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L ∧
      meromorphicOrderAt L 1 = Module.finrank ℤ E.Point := by
    first | exact? | (trace_state; fail "unclosed obligation")
  exact h
#print axioms whole_target
end GPTDoctrineRound26

/- Round 27 -/
namespace GPTDoctrineRound27
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  have hm : GPTConsolidatedAnalytic.ModularityBridge := by
    first | exact? | (trace_state; fail "unclosed obligation")
  intro E hE
  haveI := GPTConsolidatedDirect.finite_generation_all E
  obtain ⟨L,hL⟩ := GPTConsolidatedFinal.continuation_from_matching_forms hm E
  have h : ∃ a : ℕ, meromorphicOrderAt L 1 = a ∧ GPTConsolidatedDirect.freeDescent E.Point 2 = 2^a := by
    first | exact? | (trace_state; fail "unclosed obligation")
  obtain ⟨a,ha,hd⟩ := h
  exact GPTConsolidatedDirect.weakBSD_of_direct_descent E L hL.hasMeromorphicContinuation a ha hd
#print axioms whole_target
end GPTDoctrineRound27

/- Round 28 -/
namespace GPTDoctrineRound28
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  have hm : GPTConsolidatedAnalytic.ModularityBridge := by
    first | exact? | (trace_state; fail "unclosed obligation")
  intro E hE
  obtain ⟨L,hL⟩ := GPTConsolidatedFinal.continuation_from_matching_forms hm E
  apply GPTWeakBSD.close_from_jet E L hL
  all_goals first | exact? | (trace_state; fail "unclosed obligation")
#print axioms whole_target
end GPTDoctrineRound28

/- Round 29 -/
namespace GPTDoctrineRound29
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  have hm : GPTConsolidatedAnalytic.ModularityBridge := by
    first | exact? | (trace_state; fail "unclosed obligation")
  have hr : GPTConsolidatedAnalytic.CentralRankLaw := by
    first | exact? | (trace_state; fail "unclosed obligation")
  exact GPTConsolidatedFinal.whole_from_modularity_rank hm hr
#print axioms whole_target
end GPTDoctrineRound29
