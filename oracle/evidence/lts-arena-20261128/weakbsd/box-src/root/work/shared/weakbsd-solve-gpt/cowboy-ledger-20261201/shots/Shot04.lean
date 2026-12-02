import TateActual
import GPTConsolidatedFinalCore
open CowboySymSquare Campaign3Inverse Filter Complex
open scoped Topology
set_option maxHeartbeats 60000
theorem cowboy_full_target_04 : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  apply full_from_prime_only
  intro E hE
  have hc : ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L := by
    first | solve_by_elim only [GPTConsolidatedFinal.continuation_from_matching_forms,
      HasseWeil.HasAnalyticContinuation.hasMeromorphicContinuation] | (trace_state; fail "universal continuation not discharged")
  obtain ⟨L,hL⟩ := hc
  refine ⟨L,SymPrimePart E,TatePrimePart E,hL,fun _ _ => rfl,fun _ _ => rfl,?_,?_,?_⟩
  · first | solve_by_elim only [zeta_prime_half_residue, nonprimeVM_zero_residue] | (trace_state; fail "symmetric-square residue")
  · exact actual_tate_half_residue E
  · first | solve_by_elim only [continued_prime_residue] | (trace_state; fail "arithmetic prime-layer law")
#print axioms cowboy_full_target_04
