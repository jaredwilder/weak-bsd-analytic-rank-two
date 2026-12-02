import E2605GeometricRelease
/-! Exact frozen unrestricted original target. -/
set_option maxHeartbeats 0
set_option maxRecDepth 10000
theorem fearless_geometric_full :
    type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  tree_close 6 500
audit_full_bsd fearless_geometric_full
