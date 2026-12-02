import RationalLogCore
/-! Original E2605 617-panel witness: exact rational log cube.
    Chunk 35, nodes 280 through 287.
    Every proposition is proved by norm_num over ℚ, NOT assumed.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem log_receipt_node_280 :
    ValidLogNode (25588692378385683907349299078143275440/100000000000000000000000000000000000:ℚ) 7
      17046787020722168377933360413954798764 17046787020722168377933374521849998939 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_281 :
    ValidLogNode (26100466225953397585496285059706140948/100000000000000000000000000000000000:ℚ) 8
      17230084244444757724967606419804989837 17230084244444757724967620679638855442 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_282 :
    ValidLogNode (26622475550472465537206210760900263766/100000000000000000000000000000000000:ℚ) 8
      17414690728504306691894581870222308279 17414690728504306691894596231730246737 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_283 :
    ValidLogNode (27154925061481914847950334976118269041/100000000000000000000000000000000000:ℚ) 8
      17600611132190270651027072228697425569 17600611132190270651027086692240623547 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_284 :
    ValidLogNode (27698023562711553144909341675640634421/100000000000000000000000000000000000:ℚ) 8
      17787850114792104974677863009089977100 17787850114792104974677877575029621445 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_285 :
    ValidLogNode (28251984033965784207807528509153447109/100000000000000000000000000000000000:ℚ) 8
      17976412335599265035159739725259598532 17976412335599265035159754393956876102 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_286 :
    ValidLogNode (28817023714645099891963679079336516051/100000000000000000000000000000000000:ℚ) 8
      18166302453901206204785487891065925442 18166302453901206204785502662882022897 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_287 :
    ValidLogNode (29393364188938001889802952660923246372/100000000000000000000000000000000000:ℚ) 8
      18357525128987383855867893020368593492 18357525128987383855867907895664697498 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

#print axioms log_receipt_node_280
#print axioms log_receipt_node_281
#print axioms log_receipt_node_282
#print axioms log_receipt_node_283
#print axioms log_receipt_node_284
#print axioms log_receipt_node_285
#print axioms log_receipt_node_286
#print axioms log_receipt_node_287
end GPT6WitnessBridge
