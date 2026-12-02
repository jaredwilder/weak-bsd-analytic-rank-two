import RationalLogCore
/-! Original E2605 617-panel witness: exact rational log cube.
    Chunk 18, nodes 144 through 151.
    Every proposition is proved by norm_num over ℚ, NOT assumed.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem log_receipt_node_144 :
    ValidLogNode (1731508922088383636048076194750641864/100000000000000000000000000000000000:ℚ) 4
      2318760627518406670089967578378404586 2318760627518406670089969450770566766 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_145 :
    ValidLogNode (1766139100530151308769037718645654701/100000000000000000000000000000000000:ℚ) 4
      2367404385980736177622863165981374746 2367404385980736177622865064469280339 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_146 :
    ValidLogNode (1801461882540754334944418473018567795/100000000000000000000000000000000000:ℚ) 4
      2416723741414094670509658263051786577 2416723741414094670509660187816028935 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_147 :
    ValidLogNode (1837491120191569421643306842478939150/100000000000000000000000000000000000:ℚ) 4
      2466723353107937521063138383449275648 2466723353107937521063140334670448153 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_148 :
    ValidLogNode (1874240942595400810076172979328517933/100000000000000000000000000000000000:ℚ) 4
      2517407880351720101596089041033477558 2517407880351720101596091018892173591 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_149 :
    ValidLogNode (1911725761447308826277696438915088291/100000000000000000000000000000000000:ℚ) 4
      2568781982434897784421295749664027831 2568781982434897784421297754340840768 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_150 :
    ValidLogNode (1949960276676255002803250367693390056/100000000000000000000000000000000000:ℚ) 4
      2620850318646925941851544023200562062 2620850318646925941851546054876085286 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_151 :
    ValidLogNode (1988959482209780102859315375047257857/100000000000000000000000000000000000:ℚ) 4
      2673617548277259946199619375502715851 2673617548277259946199621434357542715 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

#print axioms log_receipt_node_144
#print axioms log_receipt_node_145
#print axioms log_receipt_node_146
#print axioms log_receipt_node_147
#print axioms log_receipt_node_148
#print axioms log_receipt_node_149
#print axioms log_receipt_node_150
#print axioms log_receipt_node_151
end GPT6WitnessBridge
