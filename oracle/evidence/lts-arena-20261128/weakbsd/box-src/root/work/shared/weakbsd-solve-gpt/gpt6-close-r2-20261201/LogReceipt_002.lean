import RationalLogCore
/-! Original E2605 617-panel witness: exact rational log cube.
    Chunk 2, nodes 16 through 23.
    Every proposition is proved by norm_num over ℚ, NOT assumed.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem log_receipt_node_016 :
    ValidLogNode (137278570509061218398719233294336000/100000000000000000000000000000000000:ℚ) 0
      3180741601534165528244128177884227 3180741601534165528244128177884229 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_017 :
    ValidLogNode (140024141919242442766693617960222720/100000000000000000000000000000000000:ℚ) 0
      3815181515707362119204932064928030 3815181515707362119204932064928031 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_018 :
    ValidLogNode (142824624757627291622027490319427174/100000000000000000000000000000000000:ℚ) 0
      4528829350621888027519471565776566 4528829350621888027519471565776568 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_019 :
    ValidLogNode (145681117252779837454468040125815717/100000000000000000000000000000000000:ℚ) 0
      5326344395733115565973260540065409 5326344395733115565973260540065411 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_020 :
    ValidLogNode (148594739597835434203557400928332031/100000000000000000000000000000000000:ℚ) 0
      6212385940496417047351812847430132 6212385940496417047351812847430134 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_021 :
    ValidLogNode (151566634389792142887628548946898671/100000000000000000000000000000000000:ℚ) 0
      7191613274367164784440642347506306 7191613274367164784440642347506308 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_022 :
    ValidLogNode (154597967077587985745381119925836644/100000000000000000000000000000000000:ℚ) 0
      8268685686800731090025262899929501 8268685686800731090025262899929508 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_023 :
    ValidLogNode (157689926419139745460288742324353376/100000000000000000000000000000000000:ℚ) 0
      9448262467252488276891188364335264 9448262467252488276891188364335304 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

#print axioms log_receipt_node_016
#print axioms log_receipt_node_017
#print axioms log_receipt_node_018
#print axioms log_receipt_node_019
#print axioms log_receipt_node_020
#print axioms log_receipt_node_021
#print axioms log_receipt_node_022
#print axioms log_receipt_node_023
end GPT6WitnessBridge
