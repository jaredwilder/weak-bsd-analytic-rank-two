import PrimeOnlyClose
import GPTConsolidatedFinalCore
open CowboySymSquare Campaign3Inverse Filter Complex
open scoped Topology
set_option maxHeartbeats 60000
theorem cowboy_full_target_02 : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  apply (weakBSD_iff_prime_square E).mpr
  have hMod : GPTConsolidatedAnalytic.ModularityBridge := by
    first | solve_by_elim only [GPTConsolidatedFinal.absolute_convergence_all] | (trace_state; fail "corrected modularity bridge")
  obtain ⟨L,hL⟩ := GPTConsolidatedFinal.continuation_from_matching_forms hMod E
  refine ⟨L,hL.hasMeromorphicContinuation,?_⟩
  obtain ⟨n,hn⟩ := Campaign2.finite_meromorphic_order_all E L hL.hasMeromorphicContinuation
  have hres := continued_prime_square_residue E L hL.hasMeromorphicContinuation n hn
  have hr : n = (Module.finrank ℤ E.Point:ℤ) := by
    first | solve_by_elim only [CowboySymSquare.global_rankin_selberg,CowboySymSquare.tate_half_residue] | (trace_state; fail "rank bridge not discharged")
  rw [hr] at hres
  simpa using hres
#print axioms cowboy_full_target_02
