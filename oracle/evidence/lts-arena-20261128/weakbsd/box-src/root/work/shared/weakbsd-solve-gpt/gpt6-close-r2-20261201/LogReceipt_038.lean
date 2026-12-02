import RationalLogCore
/-! Original E2605 617-panel witness: exact rational log cube.
    Chunk 38, nodes 304 through 311.
    Every proposition is proved by norm_num over ℚ, NOT assumed.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem log_receipt_node_304 :
    ValidLogNode (41157805986758333150464580834318471110/100000000000000000000000000000000000:ℚ) 8
      21816706644922841358226458563440952115 21816706644922841358226475253158790877 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_305 :
    ValidLogNode (41980962106493499813473872451004840532/100000000000000000000000000000000000:ℚ) 8
      22032712080622144341015011905675160714 22032712080622144341015028705374649587 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_306 :
    ValidLogNode (42820581348623369809743349900024937342/100000000000000000000000000000000000:ℚ) 8
      22250138599605335879203146974737295438 22250138599605335879203163884781116182 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_307 :
    ValidLogNode (43676992975595837205938216898025436088/100000000000000000000000000000000000:ℚ) 8
      22468990861161871345103649284479898855 22468990861161871345103666305237847263 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_308 :
    ValidLogNode (44550532835107753950056981235985944809/100000000000000000000000000000000000:ℚ) 8
      22689273524581206111029304348725135732 22689273524581206111029321480604599429 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_309 :
    ValidLogNode (45441543491809909029058120860705663705/100000000000000000000000000000000000:ℚ) 8
      22910991249152795549292897681147320598 22910991249152795549292914924741653509 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_310 :
    ValidLogNode (46350374361646107209639283277919776979/100000000000000000000000000000000000:ℚ) 8
      23134148694166095032207214794744299170 23134148694166095032207232151511867566 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_311 :
    ValidLogNode (47277381848879029353832068943478172518/100000000000000000000000000000000000:ℚ) 8
      23358750518910559932085041199592792066 23358750518910559932085058674790044966 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

#print axioms log_receipt_node_304
#print axioms log_receipt_node_305
#print axioms log_receipt_node_306
#print axioms log_receipt_node_307
#print axioms log_receipt_node_308
#print axioms log_receipt_node_309
#print axioms log_receipt_node_310
#print axioms log_receipt_node_311
end GPT6WitnessBridge
