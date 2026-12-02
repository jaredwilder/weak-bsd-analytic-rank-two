import FourRoutes
import DAGBatch
/-! Full unchanged BSD theorem, assembled from the compiler's proof DAG. -/
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
theorem fearless_dag_full :
    type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  apply dag_R4
  · unfold FearlessWallRoutes.Fricke
    fast_close 2 300
  · unfold FearlessWallRoutes.Lower
    fast_close 2 300
  · unfold FearlessWallRoutes.Upper
    fast_close 2 300
audit_full_bsd fearless_dag_full
