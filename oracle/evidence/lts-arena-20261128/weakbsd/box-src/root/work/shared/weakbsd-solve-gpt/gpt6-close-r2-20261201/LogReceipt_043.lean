import RationalLogCore
/-! Original E2605 617-panel witness: exact rational log cube.
    Chunk 43, nodes 344 through 351.
    Every proposition is proved by norm_num over ℚ, NOT assumed.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem log_receipt_node_344 :
    ValidLogNode (90878068086127219860671776368632956927/100000000000000000000000000000000000:ℚ) 9
      31611402814147112331763213454160839391 31611402814147112331763237496637813152 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_345 :
    ValidLogNode (92695629447849764257885211896005616065/100000000000000000000000000000000000:ℚ) 9
      31887885826977147934507736662906882946 31887885826977147934507760847075240672 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_346 :
    ValidLogNode (94549542036806759543042916133925728386/100000000000000000000000000000000000:ℚ) 9
      32165976294669286985163262146814255944 32165976294669286985163286479112547155 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_347 :
    ValidLogNode (96440532877542894733903774456604242953/100000000000000000000000000000000000:ℚ) 9
      32445678876512984856042575400372045613 32445678876512984856042599906692455698 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_348 :
    ValidLogNode (98369343535093752628581849945736327812/100000000000000000000000000000000000:ℚ) 9
      32726998231797696919458461860932013287 32726998231797696919458486644025052237 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_349 :
    ValidLogNode (100336730405795627681153486944651054368/100000000000000000000000000000000000:ℚ) 9
      33009939019812878547723706754330066626 33009939019812878547723732206376301581 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_350 :
    ValidLogNode (102343465013911540234776556683544075455/100000000000000000000000000000000000:ℚ) 9
      33294505899847985113151094558160023950 33294505899847985113151122112990123095 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_351 :
    ValidLogNode (104390334314189771039472087817214956964/100000000000000000000000000000000000:ℚ) 10
      33580703531192471988053414049743778128 33580703531192471988053441861350015147 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

#print axioms log_receipt_node_344
#print axioms log_receipt_node_345
#print axioms log_receipt_node_346
#print axioms log_receipt_node_347
#print axioms log_receipt_node_348
#print axioms log_receipt_node_349
#print axioms log_receipt_node_350
#print axioms log_receipt_node_351
end GPT6WitnessBridge
