import LocalClosing
/-! Frozen unrestricted theorem. Real local Taylor route, with the
original arithmetic moment obligations unchanged. -/
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

theorem fearless_full_local_strike :
    type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  apply FearlessLocalFricke.local_rank_route
  · unfold FearlessLocalFricke.JetExistence
    first | fast_close 2 300 | clean_close 1 300
  · unfold FearlessWallRoutes.LowerCompatible
    fast_close 2 300
  · unfold FearlessWallRoutes.Upper
    fast_close 2 300

audit_full_bsd fearless_full_local_strike
