import RationalLogCore
/-! Original E2605 617-panel witness: exact rational log cube.
    Chunk 52, nodes 416 through 423.
    Every proposition is proved by norm_num over ℚ, NOT assumed.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem log_receipt_node_416 :
    ValidLogNode (378156398319864245623798797485484299607/100000000000000000000000000000000000:ℚ) 11
      55904714388564493324418754076499711718 55904714388564493324418797063235901811 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_417 :
    ValidLogNode (385719526286261530536274773435193985599/100000000000000000000000000000000000:ℚ) 11
      56308843295313908808235214871588997765 56308843295313908808235258112763488740 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_418 :
    ValidLogNode (393433916811986761147000268903897865310/100000000000000000000000000000000000:ℚ) 11
      56714915125766214546483234799855756701 56714915125766214546483278442415514881 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_419 :
    ValidLogNode (401302595148226496369940274281975822616/100000000000000000000000000000000000:ℚ) 11
      57122934539210865911475598963420643865 57122934539210865911475643568061466761 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_420 :
    ValidLogNode (409328647051191026297339079767615339068/100000000000000000000000000000000000:ℚ) 11
      57532906194937318275525091395906324039 57532906194937318275525139011250103235 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_421 :
    ValidLogNode (417515219992214846823285861362967645849/100000000000000000000000000000000000:ℚ) 12
      57944834752235027010944502249747587435 57944834752235027010944550262574441861 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_422 :
    ValidLogNode (425865524392059143759751578590226998765/100000000000000000000000000000000000:ℚ) 12
      58358724870393447490046614606760408710 58358724870393447490046662847947591730 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_423 :
    ValidLogNode (434382834879900326634946610162031538740/100000000000000000000000000000000000:ℚ) 12
      58774581208702035085144213812000292341 58774581208702035085144262282089584306 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

#print axioms log_receipt_node_416
#print axioms log_receipt_node_417
#print axioms log_receipt_node_418
#print axioms log_receipt_node_419
#print axioms log_receipt_node_420
#print axioms log_receipt_node_421
#print axioms log_receipt_node_422
#print axioms log_receipt_node_423
end GPT6WitnessBridge
