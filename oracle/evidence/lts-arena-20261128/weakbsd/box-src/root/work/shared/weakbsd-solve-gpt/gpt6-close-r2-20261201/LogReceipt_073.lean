import RationalLogCore
/-! Original E2605 617-panel witness: exact rational log cube.
    Chunk 73, nodes 584 through 591.
    Every proposition is proved by norm_num over ℚ, NOT assumed.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem log_receipt_node_584 :
    ValidLogNode (10531744363644396318461750746379433860534/100000000000000000000000000000000000:ℚ) 16
      154670319450502058912618128835314192942 154670319450502058912618252020225869755 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_585 :
    ValidLogNode (10742379250917284244830985761307022537744/100000000000000000000000000000000000:ℚ) 16
      155466220051816999944691736837061474774 155466220051816999944691860444201467055 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_586 :
    ValidLogNode (10957226835935629929727605476533162988498/100000000000000000000000000000000000:ℚ) 16
      156264846337463333779744870445971452711 156264846337463333779744994476067396970 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_587 :
    ValidLogNode (11176371372654342528322157586063826248267/100000000000000000000000000000000000:ℚ) 16
      157066202966730515790090315175878841643 157066202966730515790090439629683369014 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_588 :
    ValidLogNode (11399898800107429378888600737785102773232/100000000000000000000000000000000000:ℚ) 16
      157870294598908001348040856540511851941 157870294598908001348040981418909443066 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_589 :
    ValidLogNode (11627896776109577966466372752540804828696/100000000000000000000000000000000000:ℚ) 16
      158677125893285245825909280053081316092 158677125893285245825909405357607509530 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_590 :
    ValidLogNode (11860454711631769525795700207591620925269/100000000000000000000000000000000000:ℚ) 16
      159486701509151704596008371224435533813 159486701509151704596008496959648450065 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_591 :
    ValidLogNode (12097663805864404916311614211743453343774/100000000000000000000000000000000000:ℚ) 16
      160299026105796833030650915555241759191 160299026105796833030651041738944725277 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

#print axioms log_receipt_node_584
#print axioms log_receipt_node_585
#print axioms log_receipt_node_586
#print axioms log_receipt_node_587
#print axioms log_receipt_node_588
#print axioms log_receipt_node_589
#print axioms log_receipt_node_590
#print axioms log_receipt_node_591
end GPT6WitnessBridge
