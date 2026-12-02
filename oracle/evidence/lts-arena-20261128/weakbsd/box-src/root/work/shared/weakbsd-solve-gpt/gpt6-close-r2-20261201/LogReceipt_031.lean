import RationalLogCore
/-! Original E2605 617-panel witness: exact rational log cube.
    Chunk 31, nodes 248 through 255.
    Every proposition is proved by norm_num over ℚ, NOT assumed.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem log_receipt_node_248 :
    ValidLogNode (13578212369443369102057083023901422539/100000000000000000000000000000000000:ℚ) 7
      11844684131413040656490093146803119165 11844684131413040656490102865616448618 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_249 :
    ValidLogNode (13849776616832236484098224684379450989/100000000000000000000000000000000000:ℚ) 7
      11988545129185358748107749917733513569 11988545129185358748107759715082389153 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_250 :
    ValidLogNode (14126772149168881213780189178067040008/100000000000000000000000000000000000:ℚ) 7
      12133566290032064545608999639398661927 12133566290032064545609009515599121978 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_251 :
    ValidLogNode (14409307592152258838055792961628380808/100000000000000000000000000000000000:ℚ) 7
      12279752273242613421306627825658199880 12279752273242613421306637781026282745 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_252 :
    ValidLogNode (14697493743995304014816908820860948424/100000000000000000000000000000000000:ℚ) 7
      12427107738106460747513419990371762854 12427107738106460747513430025223507095 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_253 :
    ValidLogNode (14991443618875210095113246997278167392/100000000000000000000000000000000000:ℚ) 7
      12575637343913061896542161647398986495 12575637343913061896542171762050430458 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_254 :
    ValidLogNode (15291272491252714297015511937223730739/100000000000000000000000000000000000:ℚ) 7
      12725345749951872240705638310599506455 12725345749951872240705648505366688474 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_255 :
    ValidLogNode (15597097941077768582955822175968205353/100000000000000000000000000000000000:ℚ) 7
      12876237615512347152316635493832958157 12876237615512347152316645769031916793 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

#print axioms log_receipt_node_248
#print axioms log_receipt_node_249
#print axioms log_receipt_node_250
#print axioms log_receipt_node_251
#print axioms log_receipt_node_252
#print axioms log_receipt_node_253
#print axioms log_receipt_node_254
#print axioms log_receipt_node_255
end GPT6WitnessBridge
