import PrimeLog

/-! Campaign 2: 14 Dirichlet inverse and continued logarithmic residue. -/
open Complex Filter
open scoped Topology
set_option maxHeartbeats 24000
set_option maxRecDepth 1000
namespace Campaign2Round18
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  obtain ⟨I,hI⟩ := Campaign2.elliptic_inverse_exists E
  have hc : ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L := by
    first | exact? | (trace_state; fail "unclosed mathematical obligation")
  obtain ⟨L,hL⟩ := hc
  apply (Campaign2.weakBSD_iff_log_residue E).mpr
  refine ⟨L,hL,?_⟩
  first | exact? | (trace_state; fail "unclosed mathematical obligation")
#print axioms whole_target
end Campaign2Round18
