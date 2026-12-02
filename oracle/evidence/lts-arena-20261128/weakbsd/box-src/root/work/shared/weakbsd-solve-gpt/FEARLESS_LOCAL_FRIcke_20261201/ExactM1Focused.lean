import LocalClosing
/-! Focused attack on the actual first-moment zero identity.
The third moment and rank-three proof are existing clean declarations. -/
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

theorem E2605_exact_first_moment_focused :
    FearlessExplicitClose.H 1=0 := by
  apply FearlessLocalFricke.E2605_peer_verified.mp
  apply FearlessExplicitClose.rank3_from_rank_one_theorem
  · intro hOrderOne
    fast_close 1 150
  · exact ne_of_gt FearlessLocalFricke.E2605_peer_M3

audit_clean E2605_exact_first_moment_focused
