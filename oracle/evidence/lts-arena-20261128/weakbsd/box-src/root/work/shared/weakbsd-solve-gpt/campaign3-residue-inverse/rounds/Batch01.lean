import WholePrime
open Complex Filter
open scoped Topology
set_option maxHeartbeats 24000
set_option maxRecDepth 1000

namespace Campaign3Round01
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  apply Campaign3Inverse.whole_iff_prime_square.mpr
  intro E hE
  first | exact? | (trace_state; fail "unclosed mathematical obligation")
#print axioms whole_target
end Campaign3Round01

namespace Campaign3Round02
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  apply (Campaign3Inverse.weakBSD_iff_prime_square E).mpr
  first | exact? | (trace_state; fail "unclosed mathematical obligation")
#print axioms whole_target
end Campaign3Round02

namespace Campaign3Round03
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  have hc : ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L := by
    first | exact? | (trace_state; fail "unclosed mathematical obligation")
  obtain ⟨L,hL⟩ := hc
  obtain ⟨n,hn⟩ := Campaign2.finite_meromorphic_order_all E L hL
  have hres := Campaign3Inverse.continued_prime_square_residue E L hL n hn
  have hr : n = (Module.finrank ℤ E.Point : ℤ) := by
    first | exact? | (trace_state; fail "unclosed mathematical obligation")
  refine ⟨L,hL,?_⟩
  rw [hn,hr]
  rfl
#print axioms whole_target
end Campaign3Round03

namespace Campaign3Round04
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  apply (Campaign2.weakBSD_iff_log_residue E).mpr
  first | exact? | (trace_state; fail "unclosed mathematical obligation")
#print axioms whole_target
end Campaign3Round04

namespace Campaign3Round05
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  apply (Campaign2.weakBSD_iff_sparse_residue_band E).mpr
  first | exact? | (trace_state; fail "unclosed mathematical obligation")
#print axioms whole_target
end Campaign3Round05

namespace Campaign3Round06
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  apply GPTConsolidated.whole_from_dyadic_test GPTConsolidatedDirect.finite_generation_all
  all_goals first | exact? | (trace_state; fail "unclosed mathematical obligation")
#print axioms whole_target
end Campaign3Round06

namespace Campaign3Round07
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  have hn := Campaign3Inverse.zero_free E
  obtain ⟨I,hI,hsI⟩ := Campaign3Inverse.actual_inverse_summable E
  apply (Campaign3Inverse.weakBSD_iff_prime_square E).mpr
  first | exact? | (trace_state; fail "unclosed mathematical obligation")
#print axioms whole_target
end Campaign3Round07
