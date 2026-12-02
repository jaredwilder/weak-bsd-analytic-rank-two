import RationalLogCore
/-! Original E2605 617-panel witness: exact rational log cube.
    Chunk 40, nodes 320 through 327.
    Every proposition is proved by norm_num over ℚ, NOT assumed.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem log_receipt_node_320 :
    ValidLogNode (56500847711514657727166702849272381561/100000000000000000000000000000000000:ℚ) 9
      25445932812273324225953004719749408105 25445932812273324225953025524106765744 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_321 :
    ValidLogNode (57630864665744950881710036906257829192/100000000000000000000000000000000000:ℚ) 9
      25685234695249488772669127340011064213 25685234695249488772669148274598822889 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_322 :
    ValidLogNode (58783481959059849899344237644382985775/100000000000000000000000000000000000:ℚ) 9
      25926032210140827831789399908811377446 25926032210140827831789420974035872142 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_323 :
    ValidLogNode (59959151598241046897331122397270645490/100000000000000000000000000000000000:ℚ) 9
      26168330016236796775626607940009983127 26168330016236796775626629136277549068 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_324 :
    ValidLogNode (61158334630205867835277744845216058399/100000000000000000000000000000000000:ℚ) 9
      26412132772826850976493536947466516955 26412132772826850976493558275183489372 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_325 :
    ValidLogNode (62381501322809985191983299742120379566/100000000000000000000000000000000000:ℚ) 9
      26657445139200445806702972445040614616 26657445139200445806702993904613328365 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_326 :
    ValidLogNode (63629131349266184895822965736962787157/100000000000000000000000000000000000:ℚ) 9
      26904271774647036638567699946591911453 26904271774647036638567721538426701762 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_327 :
    ValidLogNode (64901713976251508593739425051702042900/100000000000000000000000000000000000:ℚ) 9
      27152617338456078844400504965980043143 27152617338456078844400526690483245244 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

#print axioms log_receipt_node_320
#print axioms log_receipt_node_321
#print axioms log_receipt_node_322
#print axioms log_receipt_node_323
#print axioms log_receipt_node_324
#print axioms log_receipt_node_325
#print axioms log_receipt_node_326
#print axioms log_receipt_node_327
end GPT6WitnessBridge
