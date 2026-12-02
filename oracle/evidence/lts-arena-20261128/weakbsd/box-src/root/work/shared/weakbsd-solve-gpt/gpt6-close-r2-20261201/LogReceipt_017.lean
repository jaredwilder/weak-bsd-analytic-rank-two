import RationalLogCore
/-! Original E2605 617-panel witness: exact rational log cube.
    Chunk 17, nodes 136 through 143.
    Every proposition is proved by norm_num over ℚ, NOT assumed.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem log_receipt_node_136 :
    ValidLogNode (1477826192632204489664772864784374870/100000000000000000000000000000000000:ℚ) 3
      1953372936042169405032923969169536110 1953372936042169405032925223332102855 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_137 :
    ValidLogNode (1507382716484848579458068322080062367/100000000000000000000000000000000000:ℚ) 3
      1996779653156660432994901980816275729 1996779653156660432994903258785354625 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_138 :
    ValidLogNode (1537530370814545551047229688521663614/100000000000000000000000000000000000:ℚ) 3
      2040824692926537467808495374614359660 2040824692926537467808496693083347108 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_139 :
    ValidLogNode (1568280978230836462068174282292096886/100000000000000000000000000000000000:ℚ) 3
      2085512714641255881786489617303388489 2085512714641255881786491040315860799 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_140 :
    ValidLogNode (1599646597795453191309537767937938823/100000000000000000000000000000000000:ℚ) 3
      2130848377590271047241670051788871474 2130848377590271047241671815231012070 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_141 :
    ValidLogNode (1631639529751362255135728523296697599/100000000000000000000000000000000000:ℚ) 4
      2176836341063038336486822733777788369 2176836341063038336486824528966280690 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_142 :
    ValidLogNode (1664272320346389500238443093762631550/100000000000000000000000000000000000:ℚ) 4
      2223481264349013121834732876136246958 2223481264349013121834734696878702527 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_143 :
    ValidLogNode (1697557766753317290243211955637884181/100000000000000000000000000000000000:ℚ) 4
      2270787806737650775598185986383240499 2270787806737650775598187832860252694 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

#print axioms log_receipt_node_136
#print axioms log_receipt_node_137
#print axioms log_receipt_node_138
#print axioms log_receipt_node_139
#print axioms log_receipt_node_140
#print axioms log_receipt_node_141
#print axioms log_receipt_node_142
#print axioms log_receipt_node_143
end GPT6WitnessBridge
