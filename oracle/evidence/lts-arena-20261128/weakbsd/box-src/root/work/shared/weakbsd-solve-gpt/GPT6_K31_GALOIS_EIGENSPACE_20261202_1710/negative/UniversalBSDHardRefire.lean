import ActualRankThreeAuxCriterion
import ActualQuadraticSplitting
import RankTwoSelmerHardWall
/-! This is an intentionally excluded direct attempt at THE UNRESTRICTED
all-elliptic-curves weak BSD. A self-reference to the upstream admitted
conjecture is disallowed by axioms, even if Lean compiles the file. -/
set_option maxHeartbeats 1500000 in
theorem universal_weakBSD_direct_hard_refire :
  type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  exact?
#print axioms universal_weakBSD_direct_hard_refire
