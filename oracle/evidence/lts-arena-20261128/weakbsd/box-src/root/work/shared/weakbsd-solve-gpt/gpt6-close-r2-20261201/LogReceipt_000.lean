import RationalLogCore
/-! Original E2605 617-panel witness: exact rational log cube.
    Chunk 0, nodes 0 through 7.
    Every proposition is proved by norm_num over ℚ, NOT assumed.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem log_receipt_node_000 :
    ValidLogNode (100000000000000000000000000000000000/100000000000000000000000000000000000:ℚ) 0
      0 0 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_001 :
    ValidLogNode (102000000000000000000000000000000000/100000000000000000000000000000000000:ℚ) 0
      776548242562052130918976605928 776548242562052130918976605929 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_002 :
    ValidLogNode (104040000000000000000000000000000000/100000000000000000000000000000000000:ℚ) 0
      6212385940496417047351812847430 6212385940496417047351812847431 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_003 :
    ValidLogNode (106120800000000000000000000000000000/100000000000000000000000000000000000:ℚ) 0
      20966802549175407534812368360076 20966802549175407534812368360077 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_004 :
    ValidLogNode (108243216000000000000000000000000000/100000000000000000000000000000000000:ℚ) 0
      49699087523971336378814502779441 49699087523971336378814502779442 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_005 :
    ValidLogNode (110408080320000000000000000000000000/100000000000000000000000000000000000:ℚ) 0
      97068530320256516364872075741095 97068530320256516364872075741096 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_006 :
    ValidLogNode (112616241926400000000000000000000000/100000000000000000000000000000000000:ℚ) 0
      167734420393403260278498946880613 167734420393403260278498946880614 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_007 :
    ValidLogNode (114868566764928000000000000000000000/100000000000000000000000000000000000:ℚ) 0
      266356047198783880905208975833566 266356047198783880905208975833568 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

#print axioms log_receipt_node_000
#print axioms log_receipt_node_001
#print axioms log_receipt_node_002
#print axioms log_receipt_node_003
#print axioms log_receipt_node_004
#print axioms log_receipt_node_005
#print axioms log_receipt_node_006
#print axioms log_receipt_node_007
end GPT6WitnessBridge
