import RationalLogCore
/-! Original E2605 617-panel witness: exact rational log cube.
    Chunk 3, nodes 24 through 31.
    Every proposition is proved by norm_num over ℚ, NOT assumed.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem log_receipt_node_024 :
    ValidLogNode (160843724947522540369494517170840443/100000000000000000000000000000000000:ℚ) 0
      10735002905177808657823932600358959 10735002905177808657823932600359271 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_025 :
    ValidLogNode (164060599446472991176884407514257251/100000000000000000000000000000000000:ℚ) 0
      12133566290032064545609009467634674 12133566290032064545609009467636983 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_026 :
    ValidLogNode (167341811435402451000422095664542396/100000000000000000000000000000000000:ℚ) 0
      13648611911270628253031932825788210 13648611911270628253031932825804043 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_027 :
    ValidLogNode (170688647664110500020430537577833243/100000000000000000000000000000000000:ℚ) 0
      15284799058348872092878216534395756 15284799058348872092878216534496199 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_028 :
    ValidLogNode (174102420617392710020839148329389907/100000000000000000000000000000000000:ℚ) 0
      17046787020722168377933374452757539 17046787020722168377933374453350104 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_029 :
    ValidLogNode (177584469029740564221255931295977705/100000000000000000000000000000000000:ℚ) 0
      18939235087845889420982920438740661 18939235087845889420982920442007474 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_030 :
    ValidLogNode (181136158410335375505681049921897259/100000000000000000000000000000000000:ℚ) 0
      20966802549175407534812368343232084 20966802549175407534812368360136519 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_031 :
    ValidLogNode (184758881578542083015794670920335204/100000000000000000000000000000000000:ℚ) 0
      23134148694166095032207231985102592 23134148694166095032207232067535847 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

#print axioms log_receipt_node_024
#print axioms log_receipt_node_025
#print axioms log_receipt_node_026
#print axioms log_receipt_node_027
#print axioms log_receipt_node_028
#print axioms log_receipt_node_029
#print axioms log_receipt_node_030
#print axioms log_receipt_node_031
end GPT6WitnessBridge
