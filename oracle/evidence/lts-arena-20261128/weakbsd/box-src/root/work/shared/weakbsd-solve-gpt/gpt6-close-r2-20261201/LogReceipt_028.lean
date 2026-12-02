import RationalLogCore
/-! Original E2605 617-panel witness: exact rational log cube.
    Chunk 28, nodes 224 through 231.
    Every proposition is proved by norm_num over ℚ, NOT assumed.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem log_receipt_node_224 :
    ValidLogNode (8441866397879958408738510351466827811/100000000000000000000000000000000000:ℚ) 6
      8727954954609750209501880957028345441 8727954954609750209501887753118415625 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_225 :
    ValidLogNode (8610703725837557576913280558496164367/100000000000000000000000000000000000:ℚ) 6
      8845369825433375053748961078301897437 8845369825433375053748967935206788224 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_226 :
    ValidLogNode (8782917800354308728451546169666087654/100000000000000000000000000000000000:ℚ) 6
      8963833036384458668372781817723878674 8963833036384458668372788735714480254 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_227 :
    ValidLogNode (8958576156361394903020577093059409407/100000000000000000000000000000000000:ℚ) 6
      9083349246752456425686128689153924784 9083349246752456425686135668501127162 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_228 :
    ValidLogNode (9137747679488622801080988634920597595/100000000000000000000000000000000000:ℚ) 6
      9203923115826823698001787206451671393 9203923115826823698001794247426364581 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_229 :
    ValidLogNode (9320502633078395257102608407619009546/100000000000000000000000000000000000:ℚ) 6
      9325559302897015857632542883476753959 9325559302897015857632549986349828151 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_230 :
    ValidLogNode (9506912685739963162244660575771389736/100000000000000000000000000000000000:ℚ) 6
      9448262467252488276891181234088808116 9448262467252488276891188399131153315 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_231 :
    ValidLogNode (9697050939454762425489553787286817530/100000000000000000000000000000000000:ℚ) 6
      9572037268182696328090487772147469432 9572037268182696328090494999629975713 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

#print axioms log_receipt_node_224
#print axioms log_receipt_node_225
#print axioms log_receipt_node_226
#print axioms log_receipt_node_227
#print axioms log_receipt_node_228
#print axioms log_receipt_node_229
#print axioms log_receipt_node_230
#print axioms log_receipt_node_231
end GPT6WitnessBridge
