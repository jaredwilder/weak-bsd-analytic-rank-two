import PrimeOnlyClose
import GPTConsolidatedFinalCore
open CowboySymSquare Campaign3Inverse Filter Complex
open scoped Topology
set_option maxHeartbeats 60000
theorem cowboy_full_target_03 : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  have hfinite := GPTConsolidatedDirect.finite_generation_all E
  have hlocal := CowboySymSquare.global_rankin_selberg E
  have hnorm := CowboySymSquare.zeta_prime_half_residue
  apply (Campaign2.weakBSD_iff_log_residue E).mpr
  first | solve_by_elim only [hfinite,hlocal,hnorm,GPTConsolidatedFinal.continuation_from_matching_forms] | (trace_state; fail "need genuine universal analytic and arithmetic rank comparison")
#print axioms cowboy_full_target_03
