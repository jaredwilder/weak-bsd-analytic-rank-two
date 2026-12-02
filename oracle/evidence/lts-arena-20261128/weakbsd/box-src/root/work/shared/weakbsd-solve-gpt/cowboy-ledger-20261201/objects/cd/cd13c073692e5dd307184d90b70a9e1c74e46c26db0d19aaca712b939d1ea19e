import GPTConsolidatedFinalCore
open Complex Filter
open scoped Topology
set_option maxHeartbeats 120000
set_option maxRecDepth 1200
/-! SOLVE step 3, JSPACE: finite-index independent basis. -/
#print axioms GPTConsolidated.finite_index_basis_rank
#print axioms GPTConsolidated.finite_index_taylor_certificate
#print axioms GPTConsolidated.finite_rank_zero
#print axioms GPTConsolidated.finite_cyclic_quotient_rank
#print axioms GPTConsolidated.nontorsion_of_finrank_ne_zero
#print axioms GPTConsolidated.no_large_prime_torsion
namespace GPTDoctrineRound
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  have hc : ∃ (L : ℂ → ℂ) (r : ℕ) (v : Fin r → E.Point),
      HasseWeil.HasAnalyticContinuation E L ∧ LinearIndependent ℤ v ∧
      Finite (E.Point ⧸ Submodule.span ℤ (Set.range v)) ∧ analyticOrderAt L 1 = r := by
    first | solve_by_elim | exact? | aesop | (trace_state; fail "unclosed obligation")
  obtain ⟨L,r,v,hL,hv,hf,ha⟩ := hc
  exact GPTConsolidated.finite_index_taylor_certificate E L hL r v hv hf ha
#print axioms whole_target
end GPTDoctrineRound
