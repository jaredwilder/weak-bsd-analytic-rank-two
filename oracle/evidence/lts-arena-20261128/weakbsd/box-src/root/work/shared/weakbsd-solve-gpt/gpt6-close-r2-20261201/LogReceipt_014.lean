import RationalLogCore
/-! Original E2605 617-panel witness: exact rational log cube.
    Chunk 14, nodes 112 through 119.
    Every proposition is proved by norm_num over ℚ, NOT assumed.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem log_receipt_node_112 :
    ValidLogNode (918796299398292004719543670105254571/100000000000000000000000000000000000:ℚ) 3
      1090994369326218776187735119628543090 1090994369326218776187735969139801873 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_113 :
    ValidLogNode (937172225386257844813934543507359662/100000000000000000000000000000000000:ℚ) 3
      1120479129548057333546597727215484736 1120479129548057333546598591964309943 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_114 :
    ValidLogNode (955915669893983001710213234377506855/100000000000000000000000000000000000:ℚ) 3
      1150490389478352962250223400806458816 1150490389478352962250224280928295482 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_115 :
    ValidLogNode (975033983291862661744417499065056992/100000000000000000000000000000000000:ℚ) 3
      1181032808406561034611397654261100920 1181032808406561034611398549891394081 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_116 :
    ValidLogNode (994534662957699914979305849046358131/100000000000000000000000000000000000:ℚ) 3
      1212111045622136922942906001439046590 1212111045622136922942906912713241279 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_117 :
    ValidLogNode (1014425356216853913278891966027285293/100000000000000000000000000000000000:ℚ) 3
      1243729760414535999557533956199931411 1243729760414535999557534883253472663 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_118 :
    ValidLogNode (1034713863341190991544469805347830998/100000000000000000000000000000000000:ℚ) 3
      1275893612073213636768067032403390958 1275893612073213636768067975371723810 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_119 :
    ValidLogNode (1055408140608014811375359201454787617/100000000000000000000000000000000000:ℚ) 3
      1308607259887625206887290743909060821 1308607259887625206887291702927630289 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

#print axioms log_receipt_node_112
#print axioms log_receipt_node_113
#print axioms log_receipt_node_114
#print axioms log_receipt_node_115
#print axioms log_receipt_node_116
#print axioms log_receipt_node_117
#print axioms log_receipt_node_118
#print axioms log_receipt_node_119
end GPT6WitnessBridge
