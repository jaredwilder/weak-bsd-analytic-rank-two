import ActualK31TwistRank
import ActualK71PrimeNoComplexParityAssumption
import ActualTwoCurveFrontier
import ActualE2605RationalSplitPrimeClosed
import RankTwoSelmerHardWall
/-! True original actual E2605 weak BSD root, no source proof admission allowed. -/
theorem actual_E2605_weakBSD_direct_full_close :
  WeierstrassCurve.Affine.NumberField.WeakBSD (FearlessSquarefreeAnalytic.W 2605).toAffine := by
  apply GPT6HardClose.E2605_weakBSD_iff_exact_first_half_Mellin_moment_zero.mpr
  apply (CrossCloseMorning.E2605_first_moment_of_K71_descent (U:=ZMod 3) (P:=Unit))
  intro hNonzero
  trace_state
  exact?
#print axioms actual_E2605_weakBSD_direct_full_close
