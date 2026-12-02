import RationalLogCore
/-! Original E2605 617-panel witness: exact rational log cube.
    Chunk 5, nodes 40 through 47.
    Every proposition is proved by norm_num over ℚ, NOT assumed.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem log_receipt_node_040 :
    ValidLogNode (220803966361485219782657761142837210/100000000000000000000000000000000000:ℚ) 1
      49699087523971336378814466836169498 49699087523971336378814502954845470 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_041 :
    ValidLogNode (225220045688714924178310916365693954/100000000000000000000000000000000000:ℚ) 1
      53520481425619194915066748894316835 53520481425619194915066786841500778 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_042 :
    ValidLogNode (229724446602489222661877134693007833/100000000000000000000000000000000000:ℚ) 1
      57532906194937318275525099152593559 57532906194937318275525138973433817 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_043 :
    ValidLogNode (234318935534539007115114677386867989/100000000000000000000000000000000000:ℚ) 1
      61741021121381078772975031470635243 61741021121381078772975073210280162 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_044 :
    ValidLogNode (239005314245229787257416970934605348/100000000000000000000000000000000000:ℚ) 1
      66149485494405848720202059708077459 66149485494405848720202103411675384 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_045 :
    ValidLogNode (243785420530134383002565310353297454/100000000000000000000000000000000000:ℚ) 1
      70762958603467000429991697724555780 70762958603467000429991743437255056 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_046 :
    ValidLogNode (248661128940737070662616616560363403/100000000000000000000000000000000000:ℚ) 1
      75586099738019906215129459379705778 75586099738019906215129507146654750 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_047 :
    ValidLogNode (253634351519551812075868948891570671/100000000000000000000000000000000000:ℚ) 1
      80623568187519938388400858533163029 80623568187519938388400908399510042 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

#print axioms log_receipt_node_040
#print axioms log_receipt_node_041
#print axioms log_receipt_node_042
#print axioms log_receipt_node_043
#print axioms log_receipt_node_044
#print axioms log_receipt_node_045
#print axioms log_receipt_node_046
#print axioms log_receipt_node_047
end GPT6WitnessBridge
