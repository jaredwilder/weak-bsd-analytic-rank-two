import GPTConsolidatedFinalCore
open Complex Filter
open scoped Topology
set_option maxHeartbeats 120000
set_option maxRecDepth 1200
/-! SOLVE step 19, KBK 2/5: arithmetic rank certificate from finite span quotient. -/
#print axioms GPTConsolidated.finite_index_basis_rank
#print axioms GPTConsolidated.finite_quotient_rank_span
namespace GPTDoctrineRound
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  have h : ∃ (L : ℂ → ℂ) (r : ℕ) (v : Fin r → E.Point),
      HasseWeil.HasMeromorphicContinuation E L ∧ meromorphicOrderAt L 1 = r ∧
      LinearIndependent ℤ v ∧ Finite (E.Point ⧸ Submodule.span ℤ (Set.range v)) := by
    first | solve_by_elim | exact? | aesop | (trace_state; fail "unclosed obligation")
  obtain ⟨L,r,v,hL,ha,hv,hf⟩ := h
  exact ⟨L,hL,ha.trans (by rw [GPTConsolidated.finite_index_basis_rank E.Point r v hv hf])⟩
#print axioms whole_target
end GPTDoctrineRound
