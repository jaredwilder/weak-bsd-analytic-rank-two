import RationalLogCore
/-! Original E2605 617-panel witness: exact rational log cube.
    Chunk 48, nodes 384 through 391.
    Every proposition is proved by norm_num over ℚ, NOT assumed.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem log_receipt_node_384 :
    ValidLogNode (200662378886859981413273298849299774517/100000000000000000000000000000000000:ℚ) 10
      43970571899608304262446793958094474603 43970571899608304262446828096612919484 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_385 :
    ValidLogNode (204675626464597181041538764826285770007/100000000000000000000000000000000000:ℚ) 10
      44314987352697668185604106856681888209 44314987352697668185604143532391076308 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_386 :
    ValidLogNode (208769138993889124662369540122811485407/100000000000000000000000000000000000:ℚ) 11
      44661196632227350449183844795107169299 44661196632227350449183881793182600515 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_387 :
    ValidLogNode (212944521773766907155616930925267715115/100000000000000000000000000000000000:ℚ) 11
      45009204397486806425498791213108304626 45009204397486806425498828403131924260 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_388 :
    ValidLogNode (217203412209242245298729269543773069417/100000000000000000000000000000000000:ℚ) 11
      45359015307765491486861731494294186389 45359015307765491486861768876762626591 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_389 :
    ValidLogNode (221547480453427090204703854934648530805/100000000000000000000000000000000000:ℚ) 11
      45710634022352861005585451152524450334 45710634022352861005585488727934342724 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_390 :
    ValidLogNode (225978430062495632008797932033341501421/100000000000000000000000000000000000:ℚ) 11
      46064065200538370353982735701658732216 46064065200538370353982773470506708405 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_391 :
    ValidLogNode (230497998663745544648973890674008331449/100000000000000000000000000000000000:ℚ) 11
      46419313501611474904366370655556667249 46419313501611474904366408618339359215 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

#print axioms log_receipt_node_384
#print axioms log_receipt_node_385
#print axioms log_receipt_node_386
#print axioms log_receipt_node_387
#print axioms log_receipt_node_388
#print axioms log_receipt_node_389
#print axioms log_receipt_node_390
#print axioms log_receipt_node_391
end GPT6WitnessBridge
