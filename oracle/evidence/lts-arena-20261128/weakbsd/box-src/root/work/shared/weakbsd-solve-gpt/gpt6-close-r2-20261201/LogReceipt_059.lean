import RationalLogCore
/-! Original E2605 617-panel witness: exact rational log cube.
    Chunk 59, nodes 472 through 479.
    Every proposition is proved by norm_num over ℚ, NOT assumed.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem log_receipt_node_472 :
    ValidLogNode (1146254547448819893672526980657639772645/100000000000000000000000000000000000:ℚ) 13
      81657191172685672753156285069075902060 81657191172685672753156350448213645083 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_473 :
    ValidLogNode (1169179638397796291545977520270792568097/100000000000000000000000000000000000:ℚ) 13
      82177299112558215846829756835475274163 82177299112558215846829822491936726370 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_474 :
    ValidLogNode (1192563231165752217376897070676208419458/100000000000000000000000000000000000:ℚ) 13
      82699610896343150044450776656898194204 82699610896343150044450842591270283550 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_475 :
    ValidLogNode (1216414495789067261724435012089732587847/100000000000000000000000000000000000:ℚ) 13
      83224131183329930718332130047204297235 83224131183329930718332196260073952469 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_476 :
    ValidLogNode (1240742785704848606958923712331527239603/100000000000000000000000000000000000:ℚ) 13
      83750864632808013240786602520253219083 83750864632808013240786669012207368948 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_477 :
    ValidLogNode (1265557641418945579098102186578157784395/100000000000000000000000000000000000:ℚ) 13
      84279815904066852984126979589904593720 84279815904066852984127046361530168055 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_478 :
    ValidLogNode (1290868794247324490680064230309720940082/100000000000000000000000000000000000:ℚ) 13
      84810989656395905320666046770018046762 84810989656395905320666113821901985599 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_479 :
    ValidLogNode (1316686170132270980493665514915915358883/100000000000000000000000000000000000:ℚ) 13
      85344390549084625622716589574453139381 85344390549084625622716656907182457714 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

#print axioms log_receipt_node_472
#print axioms log_receipt_node_473
#print axioms log_receipt_node_474
#print axioms log_receipt_node_475
#print axioms log_receipt_node_476
#print axioms log_receipt_node_477
#print axioms log_receipt_node_478
#print axioms log_receipt_node_479
end GPT6WitnessBridge
