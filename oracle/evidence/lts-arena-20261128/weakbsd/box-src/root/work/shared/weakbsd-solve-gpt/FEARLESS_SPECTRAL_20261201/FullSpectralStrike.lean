import PeerIntegration
/-! Unrestricted original theorem, with newest arithmetic and
spectral machinery in one import environment. -/
set_option maxHeartbeats 0
set_option maxRecDepth 10000
theorem fearless_spectral_full :
    type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  tree_close 6 500
audit_full_bsd fearless_spectral_full
