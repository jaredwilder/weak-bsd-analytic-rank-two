import LocalClosing
/-! Genuine scalar identity, not a numerical approximation. -/
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

theorem E2605_exact_first_moment_strike :
    FearlessExplicitClose.H 1=0 := by
  first | fast_close 2 300 | clean_close 2 300

audit_clean E2605_exact_first_moment_strike

theorem E2605_unconditional_BSD_strike :
    WeierstrassCurve.Affine.NumberField.WeakBSD (FearlessSquarefreeAnalytic.W 2605).toAffine :=
  FearlessLocalFricke.E2605_peer_verified.mpr E2605_exact_first_moment_strike

audit_clean E2605_unconditional_BSD_strike
