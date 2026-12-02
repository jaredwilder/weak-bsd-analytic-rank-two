import DAGBatch
/-! The compiler must preserve exactly the intended residual propositions. -/
theorem dag_positive_control
    (hf : FearlessWallRoutes.Fricke)
    (hl : FearlessWallRoutes.Lower)
    (hu : FearlessWallRoutes.Upper) :
    type_of% @WeierstrassCurve.Affine.Rat.weakBSD :=
  dag_R4 hf hl hu
audit_clean dag_positive_control
theorem dag_defeq_control : True := by
  have h : FearlessWallRoutes.Fricke → FearlessWallRoutes.Lower →
    FearlessWallRoutes.Upper → type_of% @WeierstrassCurve.Affine.Rat.weakBSD := dag_R4
  trivial
