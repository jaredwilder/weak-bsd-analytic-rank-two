import ResidueTree
/-! The exact full theorem, in the separate symmetric-square environment. -/
set_option maxHeartbeats 0
set_option maxRecDepth 10000
theorem fearless_rankin_full :
    type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  tree_close 6 500
audit_full_bsd fearless_rankin_full
