import RationalLogCore
/-! Original E2605 617-panel witness: exact rational log cube.
    Chunk 39, nodes 312 through 319.
    Every proposition is proved by norm_num over ℚ, NOT assumed.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem log_receipt_node_312 :
    ValidLogNode (48222929485856609940908710322347735968/100000000000000000000000000000000000:ℚ) 8
      23584801382675645621239162393822004707 23584801382675645621239180008503304174 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_313 :
    ValidLogNode (49187388075573742139726884528794690687/100000000000000000000000000000000000:ℚ) 8
      23812305944750807471982363829127227408 23812305944750807471982381666796065809 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_314 :
    ValidLogNode (50171135837085216982521422219370584500/100000000000000000000000000000000000:ℚ) 8
      24041268864425500856627430785213896935 24041268864425500856627449164671405076 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_315 :
    ValidLogNode (51174558553826921322171850663757996190/100000000000000000000000000000000000:ℚ) 8
      24271694800989181147487147933024426955 24271694800989181147487168020369128473 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_316 :
    ValidLogNode (52198049724903459748615287677033156113/100000000000000000000000000000000000:ℚ) 9
      24503588413731303716874303446896642089 24503588413731303716874323734395746509 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_317 :
    ValidLogNode (53242010719401528943587593430573819235/100000000000000000000000000000000000:ℚ) 9
      24736954361941323937101681411600025929 24736954361941323937101701827704191082 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_318 :
    ValidLogNode (54306850933789559522459345299185295619/100000000000000000000000000000000000:ℚ) 9
      24971797304908697180482067269403524475 24971797304908697180482087814519085352 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_319 :
    ValidLogNode (55392987952465350712908532205169001531/100000000000000000000000000000000000:ℚ) 9
      25208121901922878819328246534166773422 25208121901922878819328267208700065012 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

#print axioms log_receipt_node_312
#print axioms log_receipt_node_313
#print axioms log_receipt_node_314
#print axioms log_receipt_node_315
#print axioms log_receipt_node_316
#print axioms log_receipt_node_317
#print axioms log_receipt_node_318
#print axioms log_receipt_node_319
end GPT6WitnessBridge
