import RationalLogCore
/-! Original E2605 617-panel witness: exact rational log cube.
    Chunk 66, nodes 528 through 535.
    Every proposition is proved by norm_num over ℚ, NOT assumed.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem log_receipt_node_528 :
    ValidLogNode (3474486993700777570459142875686242266153/100000000000000000000000000000000000:ℚ) 15
      114306310934333306588509140387290968394 114306310934333306588509234787062478117 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_529 :
    ValidLogNode (3543976733574793121868325733199967111476/100000000000000000000000000000000000:ℚ) 15
      114957009439061024864934994531357744647 114957009439061024864935089289042759044 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_530 :
    ValidLogNode (3614856268246288984305692247863966453705/100000000000000000000000000000000000:ℚ) 15
      115610172707910635094824385506497802470 115610172707910635094824480622773546705 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_531 :
    ValidLogNode (3687153393611214763991806092821245782779/100000000000000000000000000000000000:ℚ) 15
      116265805400171592650490098826570777423 116265805400171592650490194302114477003 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_532 :
    ValidLogNode (3760896461483439059271642214677670698434/100000000000000000000000000000000000:ℚ) 15
      116923912175133352904244920005436305413 116923912175133352904245015840925184859 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_533 :
    ValidLogNode (3836114390713107840457075058971224112402/100000000000000000000000000000000000:ℚ) 15
      117584497692085371228401634556954021359 117584497692085371228401730753065306177 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_534 :
    ValidLogNode (3912836678527369997266216560150648594650/100000000000000000000000000000000000:ℚ) 15
      118247566610317102995273027994983561155 118247566610317102995273124552394476842 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_535 :
    ValidLogNode (3991093412097917397211540891353661566543/100000000000000000000000000000000000:ℚ) 15
      118913123589118003577171885833384560717 118913123589118003577171982752772331781 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

#print axioms log_receipt_node_528
#print axioms log_receipt_node_529
#print axioms log_receipt_node_530
#print axioms log_receipt_node_531
#print axioms log_receipt_node_532
#print axioms log_receipt_node_533
#print axioms log_receipt_node_534
#print axioms log_receipt_node_535
end GPT6WitnessBridge
