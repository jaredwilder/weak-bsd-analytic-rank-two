import E2605LocalKummer
import RankTwoSelmerHardWall
import ActualTwoCurveFrontier
open MorningKummerClose CrossCloseMorning CrossCloseKummerFp CrossCloseKrull CrossCloseDescent groupCohomology
set_option maxHeartbeats 2000000
theorem direct_E2605 : WeierstrassCurve.Affine.NumberField.WeakBSD E0 := by
  apply true_E2605_weakBSD_of_ONLY_rank_two_global_control
  intro hn
  trace_state
  exact?
#print axioms direct_E2605
