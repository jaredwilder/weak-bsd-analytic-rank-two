import RationalLogCore
/-! Original E2605 617-panel witness: exact rational log cube.
    Chunk 58, nodes 464 through 471.
    Every proposition is proved by norm_num over ℚ, NOT assumed.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem log_receipt_node_464 :
    ValidLogNode (978317219180446623489076780402155906347/100000000000000000000000000000000000:ℚ) 13
      77575106919816763068345979255572372360 77575106919816763068346042437249869498 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_465 :
    ValidLogNode (997883563564055555958858316010199024473/100000000000000000000000000000000000:ℚ) 13
      78077751842810570733699345080730243664 78077751842810570733699408535036021846 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_466 :
    ValidLogNode (1017841234835336667078035482330403004962/100000000000000000000000000000000000:ℚ) 13
      78582563335401126524497974850034578061 78582563335401126524498038577555566031 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_467 :
    ValidLogNode (1038198059532043400419596191977011065061/100000000000000000000000000000000000:ℚ) 13
      79089546056877885813054654077345011393 79089546056877885813054718078668137105 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_468 :
    ValidLogNode (1058962020722684268427988115816551286362/100000000000000000000000000000000000:ℚ) 13
      79598704666530303971682168276521178701 79598704666530303971682232552233370910 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_469 :
    ValidLogNode (1080141261137137953796547878132882312089/100000000000000000000000000000000000:ℚ) 13
      80110043823647836372693302961422715819 80110043823647836372693367512110903272 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_470 :
    ValidLogNode (1101744086359880712872478835695539958330/100000000000000000000000000000000000:ℚ) 13
      80623568187519938388400843645909258592 80623568187519938388400908472160369239 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_471 :
    ValidLogNode (1123778968087078327129928412409450757496/100000000000000000000000000000000000:ℚ) 13
      81139282417436065391117575843840442058 81139282417436065391117640946241404655 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

#print axioms log_receipt_node_464
#print axioms log_receipt_node_465
#print axioms log_receipt_node_466
#print axioms log_receipt_node_467
#print axioms log_receipt_node_468
#print axioms log_receipt_node_469
#print axioms log_receipt_node_470
#print axioms log_receipt_node_471
end GPT6WitnessBridge
