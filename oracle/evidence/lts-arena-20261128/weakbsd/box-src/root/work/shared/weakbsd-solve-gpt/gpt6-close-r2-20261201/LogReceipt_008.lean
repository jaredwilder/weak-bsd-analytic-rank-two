import RationalLogCore
/-! Original E2605 617-panel witness: exact rational log cube.
    Chunk 8, nodes 64 through 71.
    Every proposition is proved by norm_num over ℚ, NOT assumed.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem log_receipt_node_064 :
    ValidLogNode (355149324327687480512960334807820381/100000000000000000000000000000000000:ℚ) 1
      203567462498186593807624111354028110 203567462498186593807624203833678148 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_065 :
    ValidLogNode (362252310814241230123219541503976788/100000000000000000000000000000000000:ℚ) 1
      213259561113603566453623855411750290 213259561113603566453623950866644341 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_066 :
    ValidLogNode (369497357030526054725683932334056323/100000000000000000000000000000000000:ℚ) 1
      223254513543619739430682000071847103 223254513543619739430682098777043090 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_067 :
    ValidLogNode (376887304171136575820197610980737449/100000000000000000000000000000000000:ℚ) 1
      233556979077690485051584058432311002 233556979077690485051584161427775831 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_068 :
    ValidLogNode (384425050254559307336601563200352197/100000000000000000000000000000000000:ℚ) 1
      244171617005271175629115541271795166 244171617005271175629115652692584510 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_069 :
    ValidLogNode (392113551259650493483333594464359240/100000000000000000000000000000000000:ℚ) 1
      255103086615817183476061950575086732 255103086615817183476062086489053851 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_070 :
    ValidLogNode (399955822284843503353000266353646424/100000000000000000000000000000000000:ℚ) 1
      266356047198783880905208756476410722 266356047198783880905208976903861531 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_071 :
    ValidLogNode (407954938730540373420060271680719352/100000000000000000000000000000000000:ℚ) 2
      277935158043626640229341609517030846 277935158043626640229341837109837796 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

#print axioms log_receipt_node_064
#print axioms log_receipt_node_065
#print axioms log_receipt_node_066
#print axioms log_receipt_node_067
#print axioms log_receipt_node_068
#print axioms log_receipt_node_069
#print axioms log_receipt_node_070
#print axioms log_receipt_node_071
end GPT6WitnessBridge
