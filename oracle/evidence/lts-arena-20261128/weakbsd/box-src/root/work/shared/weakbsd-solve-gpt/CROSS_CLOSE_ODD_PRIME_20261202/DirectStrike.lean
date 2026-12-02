import Heegner31Residual
import ActualTripleDescent
/-! Deliberately unchanged original hard-wall targets; isolated from release. -/
set_option maxHeartbeats 1000000
theorem exact_first_moment_strike : FearlessExplicitClose.H 1=0 := by
  exact?
#print axioms exact_first_moment_strike
theorem original_unrestricted_strike : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  exact?
#print axioms original_unrestricted_strike
