import WallDAG
import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R2
import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3
/-! All top-level OMA reductions in one compatible environment. -/
set_option maxHeartbeats 0
set_option maxRecDepth 10000
compile_wall_route root_R1 via OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1.main
compile_wall_route root_R2 via OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2.main
compile_wall_route root_R3 via OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3.main
compile_wall_route root_R4 via OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R4.main
#print axioms root_R1
#print axioms root_R2
#print axioms root_R3
#print axioms root_R4
