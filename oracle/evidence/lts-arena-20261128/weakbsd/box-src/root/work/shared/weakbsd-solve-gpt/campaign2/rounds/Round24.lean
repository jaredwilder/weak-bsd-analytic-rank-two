import PrimeLog

/-! Campaign 2: 19 retry with expanded certified environment: arithmetic rank certificate from finite span quotient. -/
open Complex Filter
open scoped Topology
set_option maxHeartbeats 24000
set_option maxRecDepth 1000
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
