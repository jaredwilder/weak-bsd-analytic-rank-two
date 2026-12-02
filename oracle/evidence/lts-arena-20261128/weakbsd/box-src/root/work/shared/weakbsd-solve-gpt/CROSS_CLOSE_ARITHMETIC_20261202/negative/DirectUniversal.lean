import E2605LocalKummer
import RankTwoSelmerHardWall
import ActualTwoCurveFrontier
import FormalConjectures.Millennium.BSD
set_option maxHeartbeats 2000000
theorem direct_all_curves : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  exact?
#print axioms direct_all_curves
