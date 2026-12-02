import RationalLogCore
/-! Original E2605 617-panel witness: exact rational log cube.
    Chunk 9, nodes 72 through 79.
    Every proposition is proved by norm_num over ℚ, NOT assumed.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem log_receipt_node_072 :
    ValidLogNode (416114037505151180888461477114333739/100000000000000000000000000000000000:ℚ) 2
      289845078439800833761245947297300544 289845078439800833761246181346320826 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_073 :
    ValidLogNode (424436318255254204506230706656620413/100000000000000000000000000000000000:ℚ) 2
      302090467676761833813707282881473292 302090467676761833813707523477003593 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_074 :
    ValidLogNode (432925044620359288596355320789752821/100000000000000000000000000000000000:ℚ) 2
      314675985043965012699511130129184668 314675985043965012699511377361521677 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_075 :
    ValidLogNode (441583545512766474368282427205547877/100000000000000000000000000000000000:ℚ) 2
      327606289830865742731443002900070230 327606289830865742731443256859510639 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_076 :
    ValidLogNode (450415216423021803855648075749658834/100000000000000000000000000000000000:ℚ) 2
      340886041326919396222288415053765559 340886041326919396222288675830606056 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_077 :
    ValidLogNode (459423520751482239932761037264652010/100000000000000000000000000000000000:ℚ) 2
      354519898821581345484832880449906225 354519898821581345484833148134443501 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_078 :
    ValidLogNode (468611991166511884731416258009945050/100000000000000000000000000000000000:ℚ) 2
      368512521604306962831861912948127803 368512521604306962831862187630658549 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_079 :
    ValidLogNode (477984230989842122426044583170143951/100000000000000000000000000000000000:ℚ) 2
      382868568964551620576161026408065873 382868568964551620576161308178886778 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

#print axioms log_receipt_node_072
#print axioms log_receipt_node_073
#print axioms log_receipt_node_074
#print axioms log_receipt_node_075
#print axioms log_receipt_node_076
#print axioms log_receipt_node_077
#print axioms log_receipt_node_078
#print axioms log_receipt_node_079
end GPT6WitnessBridge
