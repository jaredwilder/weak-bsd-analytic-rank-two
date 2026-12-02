import PeerIntegration
open FearlessUniversalRankAttack
/-! The actual residual arithmetic bridge for E2605. -/
set_option maxHeartbeats 0
set_option maxRecDepth 10000
theorem E2605_euler_index_strike :
    FearlessExplicitClose.H 1 ≠ 0 →
      index2 (FearlessSquarefreeAnalytic.W 2605) ≤
      2 * torsion2 (FearlessSquarefreeAnalytic.W 2605) := by
  tree_close 5 300
audit_clean E2605_euler_index_strike
