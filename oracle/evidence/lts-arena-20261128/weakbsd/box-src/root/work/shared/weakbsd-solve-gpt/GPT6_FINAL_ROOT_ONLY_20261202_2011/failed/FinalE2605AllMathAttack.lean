import ActualPeerK31E2605HeightTransport
import ActualUnconditionalBothFrobSigns
import K5000OrderDichotomy
import RawCMPeriod
import CMTraceMap
import RankTwoSelmerHardWall
/-! DIRECT FULL CLOSE of E2605 original weakBSD. The only required
new implication is actual analytic-rank-one => MW rank one, the
Gross-Zagier-Kolyvagin direction. Do not replace it by an assumed
hypothesis; proof search must find it in existing library or build it.
This is a failed attempt unless final theorem #print axioms excludes
sorryAx. -/
namespace NoSidequestsGZK
open WeierstrassCurve WeierstrassCurve.Affine
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

/-- EXACT ORIGINAL TARGET: full actual E2605 BSD, no smaller theorem. -/
theorem actual_E2605_weakBSD_full :
  WeierstrassCurve.Affine.NumberField.WeakBSD
    (FearlessSquarefreeAnalytic.W 2605).toAffine := by
  have h3 : FearlessExplicitClose.H 3 ≠ 0 :=
    ne_of_gt GPT6HardClose.E2605_explicit_third_half_moment_positive
  apply FearlessExplicitClose.rank3_from_rank_one_theorem ?_ h3
  intro hAnalyticRankOne
  have hThree : Module.finrank ℤ
      (FearlessSquarefreeAnalytic.W 2605).toAffine.Point = 3 :=
    FearlessClose2605Final.rank_exact
  have hNormalizedHeight :=
    FullBSDGZHeight.true_actual_K31_E2605_peer_NT_positive_iff_nontorsion
  have hTrueFrobenius :=
    GPT6HardGZKEigenspace.true_E2605_unconditional_arithmetic_prime_BOTH_frobenius_lift_signs
  exact?

#print axioms actual_E2605_weakBSD_full
end NoSidequestsGZK
