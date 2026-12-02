import RationalLogCore
/-! Original E2605 617-panel witness: exact rational log cube.
    Chunk 33, nodes 264 through 271.
    Every proposition is proved by norm_num over ℚ, NOT assumed.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem log_receipt_node_264 :
    ValidLogNode (18639975841456387387779822984613375773/100000000000000000000000000000000000:ℚ) 7
      14288288866791663323563643331255824800 14288288866791663323563654344562500939 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_265 :
    ValidLogNode (19012775358285515135535419444305643288/100000000000000000000000000000000000:ℚ) 7
      14451271588488829386853048977098551131 14451271588488829386853060073997388043 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_266 :
    ValidLogNode (19393030865451225438246127833191756153/100000000000000000000000000000000000:ℚ) 7
      14615489021891669113030615795430200578 14615489021891669113030626976237236598 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_267 :
    ValidLogNode (19780891482760249947011050389855591276/100000000000000000000000000000000000:ℚ) 7
      14780945826289637874409129300110408202 14780945826289637874409140565141682251 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_268 :
    ValidLogNode (20176509312415454945951271397652703101/100000000000000000000000000000000000:ℚ) 7
      14947646660972191043301375004998806277 14947646660972191043301386354570360661 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_269 :
    ValidLogNode (20580039498663764044870296825605757163/100000000000000000000000000000000000:ℚ) 7
      15115596185228783992020138423955006110 15115596185228783992020149858382907320 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_270 :
    ValidLogNode (20991640288637039325767702762117872306/100000000000000000000000000000000000:ℚ) 7
      15284799058348872092878205070838482277 15284799058348872092878216590438958308 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_271 :
    ValidLogNode (21411473094409780112283056817360229752/100000000000000000000000000000000000:ℚ) 7
      15455259939621910718188360459507883962 15455259939621910718188372064598151810 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

#print axioms log_receipt_node_264
#print axioms log_receipt_node_265
#print axioms log_receipt_node_266
#print axioms log_receipt_node_267
#print axioms log_receipt_node_268
#print axioms log_receipt_node_269
#print axioms log_receipt_node_270
#print axioms log_receipt_node_271
end GPT6WitnessBridge
