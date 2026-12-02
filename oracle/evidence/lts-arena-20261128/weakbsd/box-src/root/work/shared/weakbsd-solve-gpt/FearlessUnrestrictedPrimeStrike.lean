import WholePrime
import ArithmeticResidue
open Campaign3Inverse Filter Complex
open scoped Topology

theorem fearless_unrestricted_prime_strike :
    type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  have hm : GPTConsolidatedAnalytic.ModularityBridge := by
    exact?
  intro E hE
  obtain ⟨L,hL⟩ := GPTConsolidatedFinal.continuation_from_matching_forms hm E
  apply (weakBSD_iff_prime_square E).mpr
  refine ⟨L,hL.hasMeromorphicContinuation,?_⟩
  exact?

#print axioms fearless_unrestricted_prime_strike
