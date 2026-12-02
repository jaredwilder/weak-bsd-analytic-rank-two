import RationalLogCore
/-! Original E2605 617-panel witness: exact rational log cube.
    Chunk 7, nodes 56 through 63.
    Every proposition is proved by norm_num over ℚ, NOT assumed.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem log_receipt_node_056 :
    ValidLogNode (303116528648355301911464506966474560/100000000000000000000000000000000000:ℚ) 1
      136374296165777347023466925177973997 136374296165777347023466995970578904 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_057 :
    ValidLogNode (309178859221322407949693797105804051/100000000000000000000000000000000000:ℚ) 1
      143811298684794120281277961594460217 143811298684794120281278034937946636 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_058 :
    ValidLogNode (315362436405748856108687673047920132/100000000000000000000000000000000000:ℚ) 1
      151513880702767115367863287965244797 151513880702767115367863363904761263 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_059 :
    ValidLogNode (321669685133863833230861426508878534/100000000000000000000000000000000000:ℚ) 1
      159486701509151704596008418149962095 159486701509151704596008496730658359 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_060 :
    ValidLogNode (328103078836541109895478655039056104/100000000000000000000000000000000000:ℚ) 1
      167734420393403260278498866008239364 167734420393403260278498947275273520 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_061 :
    ValidLogNode (334665140413271932093388228139837226/100000000000000000000000000000000000:ℚ) 1
      176261696644977154728120145399659955 176261696644977154728120229398242461 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_062 :
    ValidLogNode (341358443221537370735255992702633970/100000000000000000000000000000000000:ℚ) 1
      185073189553328760257657770183555588 185073189553328760257657856959201661 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_063 :
    ValidLogNode (348185612085968118149961112556686649/100000000000000000000000000000000000:ℚ) 1
      194173558407913449179897254217915522 194173558407913449179897343817792018 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

#print axioms log_receipt_node_056
#print axioms log_receipt_node_057
#print axioms log_receipt_node_058
#print axioms log_receipt_node_059
#print axioms log_receipt_node_060
#print axioms log_receipt_node_061
#print axioms log_receipt_node_062
#print axioms log_receipt_node_063
end GPT6WitnessBridge
