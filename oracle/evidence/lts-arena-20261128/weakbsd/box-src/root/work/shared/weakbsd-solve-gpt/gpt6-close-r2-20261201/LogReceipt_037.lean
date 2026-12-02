import RationalLogCore
/-! Original E2605 617-panel witness: exact rational log cube.
    Chunk 37, nodes 296 through 303.
    Every proposition is proved by norm_num over ℚ, NOT assumed.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem log_receipt_node_296 :
    ValidLogNode (35127791109008965146439611977026194723/100000000000000000000000000000000000:ℚ) 8
      20139263042813760812768712328267822020 20139263042813760812768728151137390049 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_297 :
    ValidLogNode (35830346931189144449368404216566718617/100000000000000000000000000000000000:ℚ) 8
      20344067546662348755620890354813856947 20344067546662348755620906284775299218 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_298 :
    ValidLogNode (36546953869812927338355772300898052989/100000000000000000000000000000000000:ℚ) 8
      20550255859479182275370365997312224218 20550255859479182275370382034726727602 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_299 :
    ValidLogNode (37277892947209185885122887746916014048/100000000000000000000000000000000000:ℚ) 8
      20757832640553716744329924769622559411 20757832640553716744329940914851310557 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_300 :
    ValidLogNode (38023450806153369602825345501854334328/100000000000000000000000000000000000:ℚ) 8
      20966802549175407534812352185604498200 20966802549175407534812368439008683761 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_301 :
    ValidLogNode (38783919822276436994881852411891421014/100000000000000000000000000000000000:ℚ) 8
      21177170244633710019130433759117675838 21177170244633710019130450121058482899 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_302 :
    ValidLogNode (39559598218721965734779489460129249434/100000000000000000000000000000000000:ℚ) 8
      21388940386218079569596955004021727577 21388940386218079569596971474860343325 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_303 :
    ValidLogNode (40350790183096405049475079249331834422/100000000000000000000000000000000000:ℚ) 8
      21602117633217971558524701434176284765 21602117633217971558524718014273900723 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

#print axioms log_receipt_node_296
#print axioms log_receipt_node_297
#print axioms log_receipt_node_298
#print axioms log_receipt_node_299
#print axioms log_receipt_node_300
#print axioms log_receipt_node_301
#print axioms log_receipt_node_302
#print axioms log_receipt_node_303
end GPT6WitnessBridge
