import AdaptiveBatch
/-! Unrestricted target. The optimized compiler supplies the exact
closing proof, and the remaining mathematical obligations are attacked
with both the fast and broad audited searches. -/
set_option maxHeartbeats 0
set_option maxRecDepth 10000
theorem fearless_final_strike :
    type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  apply adaptive_R4
  · unfold FearlessWallRoutes.FrickeBare
    first | fast_close 2 300 | clean_close 2 600
  · unfold FearlessWallRoutes.LowerCompatible
    first | fast_close 2 300 | clean_close 2 600
  · unfold FearlessWallRoutes.Upper
    first | fast_close 2 300 | clean_close 2 600
audit_full_bsd fearless_final_strike
