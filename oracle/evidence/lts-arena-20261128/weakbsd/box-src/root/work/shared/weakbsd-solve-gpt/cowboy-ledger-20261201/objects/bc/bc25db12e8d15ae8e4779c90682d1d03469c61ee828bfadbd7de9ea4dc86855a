import PrimeLog

/-! Campaign 2 exact-target batch. -/
open Complex Filter
open scoped Topology
set_option maxHeartbeats 24000
set_option maxRecDepth 1000

namespace Campaign2Round22
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  have h : ∃ (L : ℂ → ℂ) (a : ℕ), HasseWeil.HasMeromorphicContinuation E L ∧
      meromorphicOrderAt L 1 = a := by
    first | exact? | (trace_state; fail "unclosed mathematical obligation")
  obtain ⟨L,a,hL,ha⟩ := h
  have hr : Module.finrank ℤ E.Point = a := by
    by_cases h0 : a = 0
    · subst a
      first | exact? | (trace_state; fail "unclosed mathematical obligation")
    · by_cases h1 : a = 1
      · subst a
        first | exact? | (trace_state; fail "unclosed mathematical obligation")
      · have hh : 2 ≤ a := by omega
        first | exact? | (trace_state; fail "unclosed mathematical obligation")
  exact ⟨L,hL,ha.trans (by rw [hr])⟩
#print axioms whole_target
end Campaign2Round22

namespace Campaign2Round23
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  have hm : GPTConsolidatedAnalytic.ModularityBridge := by
    first | exact? | (trace_state; fail "unclosed mathematical obligation")
  intro E hE
  obtain ⟨L,hL⟩ := GPTConsolidatedFinal.continuation_from_matching_forms hm E
  apply (Campaign2.weakBSD_iff_sparse_residue_band E).mpr
  refine ⟨L,𝓝[≠] 1,inferInstance,le_rfl,hL.hasMeromorphicContinuation,?_⟩
  first | exact? | (trace_state; fail "unclosed mathematical obligation")
#print axioms whole_target
end Campaign2Round23

namespace Campaign2Round24
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  have h : ∃ (L : ℂ → ℂ) (r : ℕ) (v : Fin r → E.Point),
      HasseWeil.HasMeromorphicContinuation E L ∧ meromorphicOrderAt L 1 = r ∧
      LinearIndependent ℤ v ∧ Finite (E.Point ⧸ Submodule.span ℤ (Set.range v)) := by
    first | exact? | (trace_state; fail "unclosed mathematical obligation")
  obtain ⟨L,r,v,hL,ha,hv,hf⟩ := h
  exact ⟨L,hL,ha.trans (by rw [GPTConsolidated.finite_index_basis_rank E.Point r v hv hf])⟩
#print axioms whole_target
end Campaign2Round24

namespace Campaign2Round25
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  have h : ∃ (L : ℂ → ℂ) (a : ℕ), HasseWeil.HasMeromorphicContinuation E L ∧
      meromorphicOrderAt L 1 = a ∧ Module.finrank ℤ E.Point % 2 = a % 2 ∧
      Module.finrank ℤ E.Point ≤ a+1 ∧ a ≤ Module.finrank ℤ E.Point+1 := by
    first | exact? | (trace_state; fail "unclosed mathematical obligation")
  obtain ⟨L,a,hL,ha,hp,h1,h2⟩ := h
  have he := GPTConsolidated.parity_squeeze hp h1 h2
  exact ⟨L,hL,ha.trans (by rw [he])⟩
#print axioms whole_target
end Campaign2Round25

namespace Campaign2Round26
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  have hc : ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L := by
    first | exact? | (trace_state; fail "unclosed mathematical obligation")
  obtain ⟨L,hL⟩ := hc
  obtain ⟨n,hn⟩ := Campaign2.finite_meromorphic_order_all E L hL
  have hr : n = (Module.finrank ℤ E.Point : ℤ) := by
    first | exact? | (trace_state; fail "unclosed mathematical obligation")
  refine ⟨L,hL,?_⟩
  rw [hn,hr]
  rfl
#print axioms whole_target
end Campaign2Round26

namespace Campaign2Round27
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  have hm : GPTConsolidatedAnalytic.ModularityBridge := by
    first | exact? | (trace_state; fail "unclosed mathematical obligation")
  intro E hE
  haveI := GPTConsolidatedDirect.finite_generation_all E
  obtain ⟨L,hL⟩ := GPTConsolidatedFinal.continuation_from_matching_forms hm E
  have h : ∃ a : ℕ, meromorphicOrderAt L 1 = a ∧ GPTConsolidatedDirect.freeDescent E.Point 2 = 2^a := by
    first | exact? | (trace_state; fail "unclosed mathematical obligation")
  obtain ⟨a,ha,hd⟩ := h
  exact GPTConsolidatedDirect.weakBSD_of_direct_descent E L hL.hasMeromorphicContinuation a ha hd
#print axioms whole_target
end Campaign2Round27

namespace Campaign2Round28
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  apply Campaign2.whole_iff_arithmetic_residue.mpr
  intro E hE
  have hc : ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L := by
    first | exact? | (trace_state; fail "unclosed mathematical obligation")
  obtain ⟨L,hL⟩ := hc
  refine ⟨L,𝓝[≠] 1,inferInstance,le_rfl,hL,?_⟩
  first | exact? | (trace_state; fail "unclosed mathematical obligation")
#print axioms whole_target
end Campaign2Round28
