import RationalLogCore
/-! Original E2605 617-panel witness: exact rational log cube.
    Chunk 45, nodes 360 through 367.
    Every proposition is proved by norm_num over ℚ, NOT assumed.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem log_receipt_node_360 :
    ValidLogNode (124756112774886816461943057750442000489/100000000000000000000000000000000000:ℚ) 10
      36230634804975104220155743412162574963 36230634804975104220155772668290109129 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_361 :
    ValidLogNode (127251235030384552791181918905450840498/100000000000000000000000000000000000:ℚ) 10
      36533396210333439667010564768289321085 36533396210333439667010594187176638671 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_362 :
    ValidLogNode (129796259730992243847005557283559857307/100000000000000000000000000000000000:ℚ) 10
      36837839619185164518780956627295217861 36837839619185164518780986209393802633 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_363 :
    ValidLogNode (132392184925612088723945668429231054453/100000000000000000000000000000000000:ℚ) 10
      37143969690819734147779704503039901026 37143969690819734147779734248801236284 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_364 :
    ValidLogNode (135040028624124330498424581797815675542/100000000000000000000000000000000000:ℚ) 10
      37451791084526603926319593909383006308 37451791084526603926319623819258575333 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_365 :
    ValidLogNode (137740829196606817108393073433771989052/100000000000000000000000000000000000:ℚ) 10
      37761308459595229226713410360184168960 37761308459595229226713440434625455367 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_366 :
    ValidLogNode (140495645780538953450560934902447428833/100000000000000000000000000000000000:ℚ) 10
      38072526475315065421273939369303024719 38072526475315065421273969608761512114 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_367 :
    ValidLogNode (143305558696149732519572153600496377409/100000000000000000000000000000000000:ℚ) 10
      38385449790975567882313966450599209315 38385449790975567882313996855526380831 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

#print axioms log_receipt_node_360
#print axioms log_receipt_node_361
#print axioms log_receipt_node_362
#print axioms log_receipt_node_363
#print axioms log_receipt_node_364
#print axioms log_receipt_node_365
#print axioms log_receipt_node_366
#print axioms log_receipt_node_367
end GPT6WitnessBridge
