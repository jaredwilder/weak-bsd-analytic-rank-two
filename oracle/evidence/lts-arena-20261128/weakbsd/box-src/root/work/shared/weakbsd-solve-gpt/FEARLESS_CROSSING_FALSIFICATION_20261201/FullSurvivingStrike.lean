import LowOrderLower
/-! Unchanged unrestricted target. The refuted crossing-rank rule is
not used. The actual lower and upper rank premises are attacked directly. -/
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem fearless_surviving_full :
    type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  apply FearlessWallRoutes.parity_pruned_route
  · unfold FearlessWallRoutes.FrickeBare
    first | fast_close 2 300 | clean_close 2 300
  · unfold FearlessWallRoutes.LowerCompatible
    first | fast_close 2 300 | clean_close 2 300
  · unfold FearlessWallRoutes.Upper
    first | fast_close 2 300 | clean_close 2 300

audit_full_bsd fearless_surviving_full
