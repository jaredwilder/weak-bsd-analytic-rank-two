import RationalLogCore
/-! Original E2605 617-panel witness: exact rational log cube.
    Chunk 42, nodes 336 through 343.
    Every proposition is proved by norm_num over ℚ, NOT assumed.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem log_receipt_node_336 :
    ValidLogNode (77563556063868951234090340862227946311/100000000000000000000000000000000000:ℚ) 9
      29456847971807906957068848229970666931 29456847971807906957068871166774653862 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_337 :
    ValidLogNode (79114827185146330258772147679472505237/100000000000000000000000000000000000:ℚ) 9
      29720639080161508379785631690007102935 29720639080161508379785654763542853380 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_338 :
    ValidLogNode (80697123728849256863947590633061955341/100000000000000000000000000000000000:ℚ) 9
      29986000369061570271911133320336359185 29986000369061570271911156531010214168 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_339 :
    ValidLogNode (82311066203426242001226542445723194447/100000000000000000000000000000000000:ℚ) 9
      30252936497797548005758138634818033143 30252936497797548005758161983036371930 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_340 :
    ValidLogNode (83957287527494766841251073294637658335/100000000000000000000000000000000000:ℚ) 9
      30521452125658896953639433147311507748 30521452125658896953639456633480962919 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_341 :
    ValidLogNode (85636433278044662178076094760530411501/100000000000000000000000000000000000:ℚ) 9
      30791551911935072487867802371674873415 30791551911935072487867825996203626826 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_342 :
    ValidLogNode (87349161943605555421637616655741019731/100000000000000000000000000000000000:ℚ) 9
      31063240515915529980756031821759008493 31063240515915529980756055585064025596 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_343 :
    ValidLogNode (89096145182477666530070368988855840125/100000000000000000000000000000000000:ℚ) 9
      31336522596889724804616907011377308896 31336522596889724804616930913921943987 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

#print axioms log_receipt_node_336
#print axioms log_receipt_node_337
#print axioms log_receipt_node_338
#print axioms log_receipt_node_339
#print axioms log_receipt_node_340
#print axioms log_receipt_node_341
#print axioms log_receipt_node_342
#print axioms log_receipt_node_343
end GPT6WitnessBridge
