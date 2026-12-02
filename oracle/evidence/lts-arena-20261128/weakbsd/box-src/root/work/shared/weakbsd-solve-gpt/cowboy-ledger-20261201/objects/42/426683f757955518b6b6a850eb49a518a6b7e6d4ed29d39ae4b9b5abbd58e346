import GPTConsolidatedNormalization

/-! Consolidated proof-search batch. -/
open Complex Filter
open scoped Topology
set_option maxHeartbeats 30000
set_option maxRecDepth 1000

/- Round 16 -/
namespace GPTDoctrineRound16
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  have hm : GPTConsolidatedAnalytic.ModularityBridge := by
    first | exact? | (trace_state; fail "unclosed obligation")
  intro E hE
  obtain ⟨L,hL⟩ := GPTConsolidatedFinal.continuation_from_matching_forms hm E
  refine ⟨L,hL.hasMeromorphicContinuation,?_⟩
  have hr : analyticOrderAt L 1 = Module.finrank ℤ E.Point := by
    first | exact? | (trace_state; fail "unclosed obligation")
  rw [(hL.1 1).meromorphicOrderAt_eq,hr]
  rfl
#print axioms whole_target
end GPTDoctrineRound16

/- Round 17 -/
namespace GPTDoctrineRound17
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  haveI := GPTConsolidatedDirect.finite_generation_all E
  have h : ∃ (L : ℂ → ℂ) (a : ℕ), HasseWeil.HasMeromorphicContinuation E L ∧
      meromorphicOrderAt L 1 = a ∧ GPTConsolidatedDirect.freeDescent E.Point 2 = 2^a := by
    first | exact? | (trace_state; fail "unclosed obligation")
  obtain ⟨L,a,hL,ha,hd⟩ := h
  exact GPTConsolidatedDirect.weakBSD_of_direct_descent E L hL a ha hd
#print axioms whole_target
end GPTDoctrineRound17

/- Round 18 -/
namespace GPTDoctrineRound18
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  have hc : ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L := by
    first | exact? | (trace_state; fail "unclosed obligation")
  obtain ⟨L,hL⟩ := hc
  refine ⟨L,hL,?_⟩
  first | exact? | (trace_state; fail "unclosed obligation")
#print axioms whole_target
end GPTDoctrineRound18

/- Round 19 -/
namespace GPTDoctrineRound19
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  have hc : ∃ (L : ℂ → ℂ) (a : ℕ), HasseWeil.HasMeromorphicContinuation E L ∧
      meromorphicOrderAt L 1 = a := by
    first | exact? | (trace_state; fail "unclosed obligation")
  obtain ⟨L,a,hL,ha⟩ := hc
  haveI := GPTConsolidatedDirect.finite_generation_all E
  have h : GPTConsolidatedDirect.freeDescent E.Point 2 = 2^a := by
    first | exact? | (trace_state; fail "unclosed obligation")
  exact GPTConsolidatedDirect.weakBSD_of_direct_descent E L hL a ha h
#print axioms whole_target
end GPTDoctrineRound19

/- Round 20 -/
namespace GPTDoctrineRound20
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  have h : ∃ (L : ℂ → ℂ) (a : ℕ), HasseWeil.HasMeromorphicContinuation E L ∧
      meromorphicOrderAt L 1 = a ∧ Module.finrank ℤ E.Point ≤ a ∧
      a ≤ Module.finrank ℤ E.Point := by
    first | exact? | (trace_state; fail "unclosed obligation")
  obtain ⟨L,a,hL,ha,h1,h2⟩ := h
  exact ⟨L,hL,ha.trans (by rw [le_antisymm h1 h2])⟩
#print axioms whole_target
end GPTDoctrineRound20

/- Round 21 -/
namespace GPTDoctrineRound21
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  have h : ∃ (Λ U : ℂ → ℂ), HasseWeil.HasAnalyticContinuation E (U * Λ) ∧
      AnalyticAt ℂ Λ 1 ∧ AnalyticAt ℂ U 1 ∧ U 1 ≠ 0 ∧
      analyticOrderAt Λ 1 = Module.finrank ℤ E.Point := by
    first | exact? | (trace_state; fail "unclosed obligation")
  obtain ⟨Λ,U,hL,hΛ,hU,hu,hr⟩ := h
  refine ⟨U*Λ,hL.hasMeromorphicContinuation,?_⟩
  rw [(hL.1 1).meromorphicOrderAt_eq,analyticOrderAt_mul hU hΛ,
    hU.analyticOrderAt_eq_zero.mpr hu,zero_add,hr]
  rfl
#print axioms whole_target
end GPTDoctrineRound21

/- Round 22 -/
namespace GPTDoctrineRound22
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  have h : ∃ (L : ℂ → ℂ) (a : ℕ), HasseWeil.HasMeromorphicContinuation E L ∧
      meromorphicOrderAt L 1 = a := by
    first | exact? | (trace_state; fail "unclosed obligation")
  obtain ⟨L,a,hL,ha⟩ := h
  have hr : Module.finrank ℤ E.Point = a := by
    by_cases h0 : a = 0
    · subst a
      first | exact? | (trace_state; fail "unclosed obligation")
    · by_cases h1 : a = 1
      · subst a
        first | exact? | (trace_state; fail "unclosed obligation")
      · have hh : 2 ≤ a := by omega
        first | exact? | (trace_state; fail "unclosed obligation")
  exact ⟨L,hL,ha.trans (by rw [hr])⟩
#print axioms whole_target
end GPTDoctrineRound22
