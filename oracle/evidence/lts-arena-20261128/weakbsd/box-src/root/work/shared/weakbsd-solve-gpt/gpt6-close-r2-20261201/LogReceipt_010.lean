import RationalLogCore
/-! Original E2605 617-panel witness: exact rational log cube.
    Chunk 10, nodes 80 through 87.
    Every proposition is proved by norm_num over ℚ, NOT assumed.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem log_receipt_node_080 :
    ValidLogNode (487543915609638964874565474833546830/100000000000000000000000000000000000:ℚ) 2
      397592700191770691030515734689355990 397592700191770691030516023638763744 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_081 :
    ValidLogNode (497294793921831744172056784330217766/100000000000000000000000000000000000:ℚ) 2
      412689574575419546507711551651633737 412689574575419546507711847869925030 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_082 :
    ValidLogNode (507240689800268379055497920016822121/100000000000000000000000000000000000:ℚ) 2
      428163851404953559320533991154534694 428163851404953559320534294732006208 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_083 :
    ValidLogNode (517385503596273746636607878417158563/100000000000000000000000000000000000:ℚ) 2
      444020189969828101781768567057694417 444020189969828101781768878084642857 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_084 :
    ValidLogNode (527733213668199221569340035985501734/100000000000000000000000000000000000:ℚ) 2
      460263249559498546204200793220748487 460263249559498546204201111787470536 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_085 :
    ValidLogNode (538287877941563206000726836705211768/100000000000000000000000000000000000:ℚ) 2
      476897689463420264900616183503332477 476897689463420264900616509700124822 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_086 :
    ValidLogNode (549053635500394470120741373439316003/100000000000000000000000000000000000:ℚ) 2
      493928168971048630183800251765081958 493928168971048630183800585682241292 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_087 :
    ValidLogNode (560034708210402359523156200908102323/100000000000000000000000000000000000:ℚ) 2
      511359347371839014366538511865632513 511359347371839014366538853593455525 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

#print axioms log_receipt_node_080
#print axioms log_receipt_node_081
#print axioms log_receipt_node_082
#print axioms log_receipt_node_083
#print axioms log_receipt_node_084
#print axioms log_receipt_node_085
#print axioms log_receipt_node_086
#print axioms log_receipt_node_087
end GPT6WitnessBridge
