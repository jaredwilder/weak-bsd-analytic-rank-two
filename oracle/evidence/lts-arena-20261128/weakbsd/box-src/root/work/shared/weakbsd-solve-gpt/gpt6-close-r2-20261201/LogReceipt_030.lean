import RationalLogCore
/-! Original E2605 617-panel witness: exact rational log cube.
    Chunk 30, nodes 240 through 247.
    Every proposition is proved by norm_num over ℚ, NOT assumed.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem log_receipt_node_240 :
    ValidLogNode (11588873515294385160750769480572464773/100000000000000000000000000000000000:ℚ) 6
      10735002905177808657823924835562106470 10735002905177808657823932638250348868 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_241 :
    ValidLogNode (11820650985600272863965784870183914068/100000000000000000000000000000000000:ℚ) 6
      10869750332775418505633116506576396002 10869750332775418505633124378218742865 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_242 :
    ValidLogNode (12057064005312278321245100567587592349/100000000000000000000000000000000000:ℚ) 6
      11005620649131773080823617004984113825 11005620649131773080823624958413249500 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_243 :
    ValidLogNode (12298205285418523887670002578939344195/100000000000000000000000000000000000:ℚ) 6
      11142618513536327755708211806825524486 11142618513536327755708219892866797949 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_244 :
    ValidLogNode (12544169391126894365423402630518131078/100000000000000000000000000000000000:ℚ) 6
      11280748585278537902599686283266491486 11280748585278537902599694696135972318 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_245 :
    ValidLogNode (12795052778949432252731870683128493699/100000000000000000000000000000000000:ℚ) 6
      11420015523647858893810825433626822143 11420015523647858893810834884754662410 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_246 :
    ValidLogNode (13050953834528420897786508096791063572/100000000000000000000000000000000000:ℚ) 7
      11560423987933746101654416401708049852 11560423987933746101654425964398402497 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_247 :
    ValidLogNode (13311972911218989315742238258726884843/100000000000000000000000000000000000:ℚ) 7
      11701978637425654898443243812747843070 11701978637425654898443253453341664948 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

#print axioms log_receipt_node_240
#print axioms log_receipt_node_241
#print axioms log_receipt_node_242
#print axioms log_receipt_node_243
#print axioms log_receipt_node_244
#print axioms log_receipt_node_245
#print axioms log_receipt_node_246
#print axioms log_receipt_node_247
end GPT6WitnessBridge
