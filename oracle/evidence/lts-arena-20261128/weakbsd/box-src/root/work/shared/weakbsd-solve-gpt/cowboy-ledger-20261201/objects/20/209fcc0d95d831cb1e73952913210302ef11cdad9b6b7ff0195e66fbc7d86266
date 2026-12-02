import ArithmeticResidue
/-! Final independent attempts at the unmodified weakBSD theorem. -/
namespace Campaign2Attack
open Complex Filter
open scoped Topology
set_option maxHeartbeats 30000

theorem whole_corrected_prime : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  apply Campaign2.whole_iff_corrected_prime_residue.mpr
  intro E hE
  first | exact? | (trace_state; fail "unclosed corrected-model/residue obligation")
#print axioms whole_corrected_prime

theorem whole_descent_residue : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  apply Campaign2.whole_iff_arithmetic_residue.mpr
  intro E hE
  first | exact? | (trace_state; fail "unclosed arithmetic/analytic residue estimate")
#print axioms whole_descent_residue

theorem whole_residue_from_modularity : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  have hm : GPTConsolidatedAnalytic.ModularityBridge := by
    first | exact? | (trace_state; fail "missing verified modularity")
  intro E hE
  obtain ⟨L,hL⟩ := GPTConsolidatedFinal.continuation_from_matching_forms hm E
  apply (Campaign2.weakBSD_iff_log_residue E).mpr
  refine ⟨L,hL.hasMeromorphicContinuation,?_⟩
  first | exact? | (trace_state; fail "missing rank-to-residue identity")
#print axioms whole_residue_from_modularity

theorem whole_from_local_central_comparison : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  have h : ∃ M : ℂ → ℂ, Meromorphic M ∧
      (∀ z : ℂ, 2 < z.re → M z = E.LSeries z) ∧
      meromorphicOrderAt M 1 = Module.finrank ℤ E.Point := by
    first | exact? | (trace_state; fail "missing global model and rank")
  obtain ⟨M,hM,he,hr⟩ := h
  obtain ⟨L,hL,ho⟩ := Campaign2.patch_from_right E M hM he
  exact ⟨L,hL,ho.trans hr⟩
#print axioms whole_from_local_central_comparison
end Campaign2Attack
