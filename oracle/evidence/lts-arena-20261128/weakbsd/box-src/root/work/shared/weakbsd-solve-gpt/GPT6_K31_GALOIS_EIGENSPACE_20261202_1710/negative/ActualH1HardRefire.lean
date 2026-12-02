import ActualAntiClassTwist
import ActualQuadraticSplitting
import RankTwoSelmerHardWall
import ActualTwoCurveFrontier
/-! Direct attempted closure. This file is NEGATIVE and must not enter production
unless the missing arithmetic bridge is actually kernel-proved. -/
set_option maxHeartbeats 2000000 in
theorem true_E2605_direct_first_moment_hard_refire :
   FearlessExplicitClose.H 1=0 := by
  apply MorningKummerClose.true_E2605_first_moment_zero_of_ONLY_rank_two_global_control
  intro hNonzero
  exact?
#print axioms true_E2605_direct_first_moment_hard_refire
