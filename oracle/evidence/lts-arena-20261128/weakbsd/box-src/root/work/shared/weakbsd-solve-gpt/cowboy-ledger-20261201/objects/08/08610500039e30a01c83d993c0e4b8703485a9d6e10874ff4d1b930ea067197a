import WholePrime
open Complex Filter
open scoped Topology
set_option maxHeartbeats 24000
set_option maxRecDepth 1000

namespace Campaign3Round08
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  have hsum := Campaign3Inverse.mangoldt_summable E
  have hprime := Campaign3Inverse.mangoldt_identity E
  apply (Campaign2.weakBSD_iff_log_residue E).mpr
  first | exact? | (trace_state; fail "unclosed mathematical obligation")
#print axioms whole_target
end Campaign3Round08

namespace Campaign3Round09
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  have hz := Campaign3Inverse.higher_zero_residue E
  have hd := Campaign3Inverse.prime_decomposition E
  apply (Campaign3Inverse.weakBSD_iff_prime_square E).mpr
  first | exact? | (trace_state; fail "unclosed mathematical obligation")
#print axioms whole_target
end Campaign3Round09

namespace Campaign3Round10
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  apply GPTConsolidated.whole_from_small_sha_two GPTConsolidatedDirect.finite_generation_all
  all_goals first | exact? | (trace_state; fail "unclosed mathematical obligation")
#print axioms whole_target
end Campaign3Round10

namespace Campaign3Round11
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  have h3 : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1.H3 := by
    first | exact? | (trace_state; fail "unclosed mathematical obligation")
  apply (GPTConsolidatedEquiv.weakBSD_iff_stabilization GPTConsolidatedDirect.finite_generation_all h3).mpr
  first | exact? | (trace_state; fail "unclosed mathematical obligation")
#print axioms whole_target
end Campaign3Round11

namespace Campaign3Round12
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  have hm : GPTConsolidatedAnalytic.ModularityBridge := by
    first | exact? | (trace_state; fail "unclosed mathematical obligation")
  intro E hE
  obtain ⟨L,hL⟩ := GPTConsolidatedFinal.continuation_from_matching_forms hm E
  apply (Campaign3Inverse.weakBSD_iff_prime_square E).mpr
  refine ⟨L,hL.hasMeromorphicContinuation,?_⟩
  first | exact? | (trace_state; fail "unclosed mathematical obligation")
#print axioms whole_target
end Campaign3Round12

namespace Campaign3Round13
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  have hs : WeierstrassCurve.Affine.NumberField.StrongBSD E := by
    first | exact? | (trace_state; fail "unclosed mathematical obligation")
  exact hs.weakBSD
#print axioms whole_target
end Campaign3Round13

namespace Campaign3Round14
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  have hc : ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L := by
    first | exact? | (trace_state; fail "unclosed mathematical obligation")
  obtain ⟨L,hL⟩ := hc
  apply (Campaign3Inverse.weakBSD_iff_prime_square E).mpr
  refine ⟨L,hL,?_⟩
  first | exact? | (trace_state; fail "unclosed mathematical obligation")
#print axioms whole_target
end Campaign3Round14
