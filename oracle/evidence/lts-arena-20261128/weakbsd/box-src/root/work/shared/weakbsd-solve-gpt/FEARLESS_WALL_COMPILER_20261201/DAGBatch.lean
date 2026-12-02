import WallDAG
set_option maxHeartbeats 0
set_option maxRecDepth 10000
compile_wall_dag dag_R4 via OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R4.main
compile_wall_dag dag_fricke via FearlessWallRoutes.fricke_route
#print axioms dag_R4
#print axioms dag_fricke
