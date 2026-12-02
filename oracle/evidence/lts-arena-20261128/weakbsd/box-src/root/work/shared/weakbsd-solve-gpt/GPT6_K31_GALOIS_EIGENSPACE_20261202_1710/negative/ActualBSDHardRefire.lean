import ActualAntiClassTwist
import ActualQuadraticSplitting
import RankTwoSelmerHardWall
import ActualTwoCurveFrontier
/-! Direct attempted unconditional E2605 weak BSD. Negative proof. -/
set_option maxHeartbeats 2000000 in
theorem true_E2605_direct_weakBSD_hard_refire :
    WeierstrassCurve.Affine.NumberField.WeakBSD
       (FearlessSquarefreeAnalytic.W 2605).toAffine := by
  apply MorningKummerClose.true_E2605_weakBSD_of_ONLY_rank_two_global_control
  intro hNonzero
  exact?
#print axioms true_E2605_direct_weakBSD_hard_refire
