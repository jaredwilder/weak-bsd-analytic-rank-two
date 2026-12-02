import ActualK31TwistRank
import ActualK71PrimeNoComplexParityAssumption
import ActualTwoCurveFrontier
import ActualE2605RationalSplitPrimeClosed
import RankTwoSelmerHardWall
/-! True actual E2605 H1=0 root. This is NEGATIVE unless all goals
closed and #print axioms excludes sorryAx. Do not ship as production. -/
theorem actual_E2605_H1_direct_full_close : FearlessExplicitClose.H 1 = 0 := by
  apply (CrossCloseMorning.E2605_first_moment_of_K71_descent (U:=ZMod 3) (P:=Unit))
  intro hNonzero
  trace_state
  exact?
#print axioms actual_E2605_H1_direct_full_close
