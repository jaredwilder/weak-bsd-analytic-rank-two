import CrossingDAG
/-! Original unrestricted target; no assumption introduced as an axiom. -/
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
theorem fearless_crossing_full :
    type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  apply crossing_dag
  · unfold FearlessWallRoutes.FrickeBare
    fast_close 2 300
  · unfold FearlessWallRoutes.LowerCompatible
    fast_close 2 300
  · unfold FearlessSignVariation.CrossingRankLaw
    first | fast_close 2 300 | clean_close 2 200
audit_full_bsd fearless_crossing_full
