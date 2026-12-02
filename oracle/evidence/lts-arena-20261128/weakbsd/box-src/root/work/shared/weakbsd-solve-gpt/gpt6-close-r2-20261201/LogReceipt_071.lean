import RationalLogCore
/-! Original E2605 617-panel witness: exact rational log cube.
    Chunk 71, nodes 568 through 575.
    Every proposition is proved by norm_num over ℚ, NOT assumed.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem log_receipt_node_568 :
    ValidLogNode (7671805092805243993911346000496362102228/100000000000000000000000000000000000:ℚ) 16
      142302800918336839797422904072719823288 142302800918336839797423020600236977979 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_569 :
    ValidLogNode (7825241194661348873789572920506289344272/100000000000000000000000000000000000:ℚ) 16
      143055724233715426616362932244691421353 143055724233715426616363049182877921800 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_570 :
    ValidLogNode (7981746018554575851265364378916415131157/100000000000000000000000000000000000:ℚ) 16
      143811298684794120281277917802076795167 143811298684794120281278035151655014900 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_571 :
    ValidLogNode (8141380938925667368290671666494743433780/100000000000000000000000000000000000:ℚ) 16
      144569528930862376164480646258735579564 144569528930862376164480764020427892090 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_572 :
    ValidLogNode (8304208557704180715656485099824638302455/100000000000000000000000000000000000:ℚ) 16
      145330419631209649638283903128527410478 145330419631209649638284021303056189318 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_573 :
    ValidLogNode (8470292728858264329969614801821131068504/100000000000000000000000000000000000:ℚ) 16
      146093975445125396075000473925311923873 146093975445125396075000592513399542546 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_574 :
    ValidLogNode (8639698583435429616569007097857553689874/100000000000000000000000000000000000:ℚ) 16
      146860201031899070846943144162948754554 146860201031899070846943263165317586568 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_575 :
    ValidLogNode (8812492555104138208900387239814704763671/100000000000000000000000000000000000:ℚ) 16
      147629101050820129326424699355297538471 147629101050820129326424818772669957368 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

#print axioms log_receipt_node_568
#print axioms log_receipt_node_569
#print axioms log_receipt_node_570
#print axioms log_receipt_node_571
#print axioms log_receipt_node_572
#print axioms log_receipt_node_573
#print axioms log_receipt_node_574
#print axioms log_receipt_node_575
end GPT6WitnessBridge
