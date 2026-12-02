import RationalLogCore
/-! Original E2605 617-panel witness: exact rational log cube.
    Chunk 57, nodes 456 through 463.
    Every proposition is proved by norm_num over ℚ, NOT assumed.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem log_receipt_node_456 :
    ValidLogNode (834984326539997107742073174212783830702/100000000000000000000000000000000000:ℚ) 13
      73631384926614589584014292980425803910 73631384926614589584014354002206478423 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_457 :
    ValidLogNode (851684013070797049896914637697039507316/100000000000000000000000000000000000:ℚ) 13
      74116865027254805649065825751358851062 74116865027254805649065887041072378735 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_458 :
    ValidLogNode (868717693332212990894852930450980297462/100000000000000000000000000000000000:ℚ) 13
      74604474423176126861060338355561276981 74604474423176126861060399913794586051 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_459 :
    ValidLogNode (886092047198857250712749989059999903411/100000000000000000000000000000000000:ℚ) 13
      75094217773668008592310616306892716729 75094217773668008592310678134232735936 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_460 :
    ValidLogNode (903813888142834395727004988841199901479/100000000000000000000000000000000000:ℚ) 13
      75586099738019906215129445119212806143 75586099738019906215129507216246464218 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_461 :
    ValidLogNode (921890165905691083641545088618023899508/100000000000000000000000000000000000:ℚ) 13
      76080124975521275101829610306381181042 76080124975521275101829672673695405967 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_462 :
    ValidLogNode (940327969223804905314375990390384377498/100000000000000000000000000000000000:ℚ) 13
      76576298145461570624723897382257476497 76576298145461570624723960020439197011 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_463 :
    ValidLogNode (959134528608281003420663510198192065047/100000000000000000000000000000000000:ℚ) 13
      77074623907130248156125091860701328325 77074623907130248156125154770337473163 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

#print axioms log_receipt_node_456
#print axioms log_receipt_node_457
#print axioms log_receipt_node_458
#print axioms log_receipt_node_459
#print axioms log_receipt_node_460
#print axioms log_receipt_node_461
#print axioms log_receipt_node_462
#print axioms log_receipt_node_463
end GPT6WitnessBridge
