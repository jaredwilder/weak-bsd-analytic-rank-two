import FixedPrimeRankThree
import DegreeOneSixFrobenius
import RankTwoSelmerHardWall
import ActualTwoCurveFrontier

set_option maxHeartbeats 1500000 in
theorem actual_H1_refire : FearlessExplicitClose.H 1 = 0 := by
  apply MorningKummerClose.true_E2605_first_moment_zero_of_ONLY_rank_two_global_control
  intro hNonzero
  trace_state
  exact?

#print axioms actual_H1_refire
