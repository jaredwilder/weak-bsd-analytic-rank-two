import RationalLogCore
/-! Original E2605 617-panel witness: exact rational log cube.
    Chunk 69, nodes 552 through 559.
    Every proposition is proved by norm_num over ℚ, NOT assumed.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem log_receipt_node_552 :
    ValidLogNode (5588494303485523488804495876637540469836/100000000000000000000000000000000000:ℚ) 15
      130612780347298397939743685272982784681 130612780347298397939743788449631592362 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_553 :
    ValidLogNode (5700264189555233958580585794170291279232/100000000000000000000000000000000000:ℚ) 15
      131323919154841205857623225187891784635 131323919154841205857623328738884002787 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_554 :
    ValidLogNode (5814269473346338637752197510053697104816/100000000000000000000000000000000000:ℚ) 15
      132037634549452834664473154265785136177 132037634549452834664473258192520633275 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_555 :
    ValidLogNode (5930554862813265410507241460254771046912/100000000000000000000000000000000000:ℚ) 15
      132753931190422739732606258017846171424 132753931190422739732606362324411116304 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_556 :
    ValidLogNode (6049165960069530718717386289459866467850/100000000000000000000000000000000000:ℚ) 15
      133472813737040376434335321946209069397 133472813737040376434335426648462048067 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_557 :
    ValidLogNode (6170149279270921333091734015249063797207/100000000000000000000000000000000000:ℚ) 15
      134194286848595200141973131516071548203 134194286848595200141973236678741594606 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_558 :
    ValidLogNode (6293552264856339759753568695554045073151/100000000000000000000000000000000000:ℚ) 15
      134918355184376666227832472049375823107 134918355184376666227832577929987688373 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_559 :
    ValidLogNode (6419423310153466554948640069465125974614/100000000000000000000000000000000000:ℚ) 15
      135645023403674230064226128338574000160 135645023403674230064226235919579310076 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

#print axioms log_receipt_node_552
#print axioms log_receipt_node_553
#print axioms log_receipt_node_554
#print axioms log_receipt_node_555
#print axioms log_receipt_node_556
#print axioms log_receipt_node_557
#print axioms log_receipt_node_558
#print axioms log_receipt_node_559
end GPT6WitnessBridge
