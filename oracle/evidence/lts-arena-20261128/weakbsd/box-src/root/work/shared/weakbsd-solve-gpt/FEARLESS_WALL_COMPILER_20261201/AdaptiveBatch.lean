import AdaptiveDAG
/-! Independently assemble all four reduction lanes with current rules. -/
set_option maxHeartbeats 0
set_option maxRecDepth 10000
compile_adaptive_dag adaptive_R1 via OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1.main using
  [FearlessWallRoutes.finite_generation_R1]
compile_adaptive_dag adaptive_R2 via OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2.main using
  [FearlessWallRoutes.fricke_of_bare, FearlessWallRoutes.lower_of_compatible]
compile_adaptive_dag adaptive_R3 via OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3.main using
  [FearlessWallRoutes.finite_order_R3, FearlessWallRoutes.fricke_of_bare]
compile_adaptive_dag adaptive_R4 via OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R4.main using
  [FearlessWallRoutes.finite_generation, FearlessWallRoutes.fricke_continuation,
   FearlessWallRoutes.fricke_comparison, FearlessWallRoutes.fricke_of_bare,
   FearlessWallRoutes.lower_of_compatible]
#print axioms adaptive_R1
#print axioms adaptive_R2
#print axioms adaptive_R3
#print axioms adaptive_R4
