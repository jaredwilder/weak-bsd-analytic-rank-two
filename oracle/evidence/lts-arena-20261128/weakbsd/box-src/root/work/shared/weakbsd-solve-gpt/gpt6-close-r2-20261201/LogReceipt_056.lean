import RationalLogCore
/-! Original E2605 617-panel witness: exact rational log cube.
    Chunk 56, nodes 448 through 455.
    Every proposition is proved by norm_num over ℚ, NOT assumed.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem log_receipt_node_448 :
    ValidLogNode (712651082796547442527487701928785695925/100000000000000000000000000000000000:ℚ) 12
      69823639636878001676015047656083756231 69823639636878001676015102024947768644 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_449 :
    ValidLogNode (726904104452478391378037455967361409843/100000000000000000000000000000000000:ℚ) 12
      70292253109689769968783020279362699451 70292253109689769968783074891813762344 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_450 :
    ValidLogNode (741442186541527959205598205086708638039/100000000000000000000000000000000000:ℚ) 12
      70762958603467000429991688622816427817 70762958603467000429991743481667061205 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_451 :
    ValidLogNode (756271030272358518389710169188442810799/100000000000000000000000000000000000:ℚ) 12
      71235760777499148431953838192490042657 71235760777499148431953893308398613787 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_452 :
    ValidLogNode (771396450877805688757504372572211667014/100000000000000000000000000000000000:ℚ) 12
      71710664291075669346982254469797540143 71710664291075669346982309886007164218 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_453 :
    ValidLogNode (786824379895361802532654460023655900354/100000000000000000000000000000000000:ℚ) 12
      72187673803486018547389722840576307674 72187673803486018547389778728938509588 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_454 :
    ValidLogNode (802560867493269038583307549224129018361/100000000000000000000000000000000000:ℚ) 12
      72666793974019651405489028337220967748 72666793974019651405489085353402157396 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_455 :
    ValidLogNode (818612084843134419354973700208611598728/100000000000000000000000000000000000:ℚ) 12
      73148029461966023293592954743145663136 73148029461966023293593015282245339641 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

#print axioms log_receipt_node_448
#print axioms log_receipt_node_449
#print axioms log_receipt_node_450
#print axioms log_receipt_node_451
#print axioms log_receipt_node_452
#print axioms log_receipt_node_453
#print axioms log_receipt_node_454
#print axioms log_receipt_node_455
end GPT6WitnessBridge
