import RationalLogCore
/-! Original E2605 617-panel witness: exact rational log cube.
    Chunk 62, nodes 496 through 503.
    Every proposition is proved by norm_num over ℚ, NOT assumed.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem log_receipt_node_496 :
    ValidLogNode (1843678511497049118123643922790553709474/100000000000000000000000000000000000:ℚ) 14
      94757473051304325251920745174424958275 94757473051304325251920822924931593834 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_497 :
    ValidLogNode (1880552081726990100486116801246364783663/100000000000000000000000000000000000:ℚ) 14
      95331759208963937598664172064341599751 95331759208963937598664250128674381115 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_498 :
    ValidLogNode (1918163123361529902495839137271292079336/100000000000000000000000000000000000:ℚ) 14
      95908361033482869984861999341868113541 95908361033482869984862077720659117855 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_499 :
    ValidLogNode (1956526385828760500545755920016717920922/100000000000000000000000000000000000:ℚ) 14
      96487283184150577782827012520864135545 96487283184150577782827091214745439038 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_500 :
    ValidLogNode (1995656913545335710556671038417052279340/100000000000000000000000000000000000:ℚ) 14
      97068530320256516364871997115189300715 97068530320256516364872076124792980512 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_501 :
    ValidLogNode (2035570051816242424767804459185393324926/100000000000000000000000000000000000:ℚ) 14
      97652107101090141103309738638703244938 97652107101090141103309817964661377878 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_502 :
    ValidLogNode (2076281452852567273263160548369101191424/100000000000000000000000000000000000:ℚ) 14
      98238018185940907370453022605265603787 98238018185940907370453102248210266977 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_503 :
    ValidLogNode (2117807081909618618728423759336483215252/100000000000000000000000000000000000:ℚ) 14
      98826268234098270538614634528736013123 98826268234098270538614714489299282807 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

#print axioms log_receipt_node_496
#print axioms log_receipt_node_497
#print axioms log_receipt_node_498
#print axioms log_receipt_node_499
#print axioms log_receipt_node_500
#print axioms log_receipt_node_501
#print axioms log_receipt_node_502
#print axioms log_receipt_node_503
end GPT6WitnessBridge
