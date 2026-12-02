import RationalLogCore
/-! Original E2605 617-panel witness: exact rational log cube.
    Chunk 53, nodes 424 through 431.
    Every proposition is proved by norm_num over ℚ, NOT assumed.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem log_receipt_node_424 :
    ValidLogNode (443070491577498333167645542365272169514/100000000000000000000000000000000000:ℚ) 12
      59192408426450245168550085379326874097 59192408426450245168550134078860055368 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_425 :
    ValidLogNode (451931901409048299830998453212577612904/100000000000000000000000000000000000:ℚ) 12
      59612211182927533112577014822599789789 59612211182927533112577063752118640062 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_426 :
    ValidLogNode (460970539437229265827618422276829165162/100000000000000000000000000000000000:ℚ) 12
      60033994137423354289537787655678674537 60033994137423354289537836815724974182 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_427 :
    ValidLogNode (470189950225973851144170790722365748465/100000000000000000000000000000000000:ℚ) 12
      60457761949227164071745189392423164144 60457761949227164071745238783538693507 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_428 :
    ValidLogNode (479593749230493328167054206536813063434/100000000000000000000000000000000000:ℚ) 12
      60883519277628417831512005546692894182 60883519277628417831512055169419433188 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_429 :
    ValidLogNode (489185624215103194730395290667549324702/100000000000000000000000000000000000:ℚ) 12
      61311270781916570941151021632347500424 61311270781916570941151071487226829004 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_430 :
    ValidLogNode (498969336699405258625003196480900311196/100000000000000000000000000000000000:ℚ) 12
      61741021121381078772975023163246618035 61741021121381078772975073250820516745 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_431 :
    ValidLogNode (508948723433393363797503260410518317419/100000000000000000000000000000000000:ℚ) 12
      62172774955311396699296795653249882779 62172774955311396699296845974060131559 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

#print axioms log_receipt_node_424
#print axioms log_receipt_node_425
#print axioms log_receipt_node_426
#print axioms log_receipt_node_427
#print axioms log_receipt_node_428
#print axioms log_receipt_node_429
#print axioms log_receipt_node_430
#print axioms log_receipt_node_431
end GPT6WitnessBridge
