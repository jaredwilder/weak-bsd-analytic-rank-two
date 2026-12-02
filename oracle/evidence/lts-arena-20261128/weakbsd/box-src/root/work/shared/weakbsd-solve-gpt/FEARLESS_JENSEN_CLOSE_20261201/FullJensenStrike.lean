import TreeHarness
/-! Full unchanged BSD target, no auxiliary theorem admitted. -/
set_option maxHeartbeats 0
set_option maxRecDepth 10000
theorem fearless_jensen_full :
    type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  tree_close 5 500

audit_full_bsd fearless_jensen_full
