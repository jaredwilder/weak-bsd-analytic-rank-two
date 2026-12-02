import PrimeLog

/-! Campaign 2 exact-target batch. -/
open Complex Filter
open scoped Topology
set_option maxHeartbeats 24000
set_option maxRecDepth 1000

namespace Campaign2Round08
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  have h : ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L := by
    first | exact? | (trace_state; fail "unclosed mathematical obligation")
  obtain ⟨L,hL⟩ := h
  obtain ⟨n,hn⟩ := Campaign2.finite_meromorphic_order_all E L hL
  apply Campaign2.close_from_log_residue E L hL n hn
  first | exact? | (trace_state; fail "unclosed mathematical obligation")
#print axioms whole_target
end Campaign2Round08

namespace Campaign2Round09
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  have h : ∃ M : ℂ → ℂ, Meromorphic M ∧ (∀ z : ℂ, 2 < z.re → M z = E.LSeries z) := by
    first | exact? | (trace_state; fail "unclosed mathematical obligation")
  obtain ⟨M,hM,hmatch⟩ := h
  obtain ⟨L,hL,ho⟩ := Campaign2.patch_from_right E M hM hmatch
  apply (Campaign2.weakBSD_iff_log_residue E).mpr
  refine ⟨L,hL,?_⟩
  first | exact? | (trace_state; fail "unclosed mathematical obligation")
#print axioms whole_target
end Campaign2Round09

namespace Campaign2Round10
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  apply GPTConsolidated.whole_from_small_sha_two GPTConsolidatedDirect.finite_generation_all
  all_goals first | exact? | (trace_state; fail "unclosed mathematical obligation")
#print axioms whole_target
end Campaign2Round10

namespace Campaign2Round11
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  have h3 : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1.H3 := by
    first | exact? | (trace_state; fail "unclosed mathematical obligation")
  apply (GPTConsolidatedEquiv.weakBSD_iff_stabilization GPTConsolidatedDirect.finite_generation_all h3).mpr
  first | exact? | (trace_state; fail "unclosed mathematical obligation")
#print axioms whole_target
end Campaign2Round11

namespace Campaign2Round12
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  have hm : GPTConsolidatedAnalytic.ModularityBridge := by
    first | exact? | (trace_state; fail "unclosed mathematical obligation")
  intro E hE
  obtain ⟨L,hL⟩ := GPTConsolidatedFinal.continuation_from_matching_forms hm E
  apply (Campaign2.weakBSD_iff_log_residue E).mpr
  refine ⟨L,hL.hasMeromorphicContinuation,?_⟩
  first | exact? | (trace_state; fail "unclosed mathematical obligation")
#print axioms whole_target
end Campaign2Round12

namespace Campaign2Round13
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  have hs : WeierstrassCurve.Affine.NumberField.StrongBSD E := by
    first | exact? | (trace_state; fail "unclosed mathematical obligation")
  exact hs.weakBSD
#print axioms whole_target
end Campaign2Round13

namespace Campaign2Round14
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  have hc : ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L := by
    first | exact? | (trace_state; fail "unclosed mathematical obligation")
  obtain ⟨L,hL⟩ := hc
  obtain ⟨n,hn⟩ := Campaign2.finite_meromorphic_order_all E L hL
  have hr : ∃ l : Filter ℂ, l.NeBot ∧ l ≤ 𝓝[≠] (1:ℂ) ∧
      ∀ᶠ z in l, |((z-1)*logDeriv L z).re -
        (Module.finrank ℤ E.Point:ℝ)| ≤ 1/2 := by
    first | exact? | (trace_state; fail "unclosed mathematical obligation")
  obtain ⟨l,hl0,hl,hb⟩ := hr
  letI := hl0
  have he := Campaign2.residue_band_order L n (Module.finrank ℤ E.Point : ℤ)
    l hl (hL.1 1) hn (by exact_mod_cast hb)
  refine ⟨L,hL,?_⟩
  rw [hn,he]
  rfl
#print axioms whole_target
end Campaign2Round14
