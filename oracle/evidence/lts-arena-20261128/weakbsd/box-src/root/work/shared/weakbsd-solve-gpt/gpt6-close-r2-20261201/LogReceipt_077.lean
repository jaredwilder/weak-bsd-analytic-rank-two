import RationalLogCore
/-! Original E2605 617-panel witness: exact rational log cube.
    Chunk 77, nodes 616 through 617.
    Every proposition is proved by norm_num over ℚ, NOT assumed.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem log_receipt_node_616 :
    ValidLogNode (19847499758920141290052405962632946514639/100000000000000000000000000000000000:ℚ) 17
      181514188196649648888234426266045744154 181514188196649648888234571886434017914 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_617 :
    ValidLogNode (20244449754098544115853454081885605444931/100000000000000000000000000000000000:ℚ) 17
      0 182399621704139024282794614637414205713 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

#print axioms log_receipt_node_616
#print axioms log_receipt_node_617
end GPT6WitnessBridge
