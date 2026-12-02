import RationalLogCore
/-! Original E2605 617-panel witness: exact rational log cube.
    Chunk 67, nodes 536 through 543.
    Every proposition is proved by norm_num over ℚ, NOT assumed.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem log_receipt_node_536 :
    ValidLogNode (4070915280339875745155771709180734797873/100000000000000000000000000000000000:ℚ) 15
      119581173287777528346410993586016654940 119581173287777528346411090868058506899 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_537 :
    ValidLogNode (4152333585946673260058887143364349493830/100000000000000000000000000000000000:ℚ) 15
      120251720365585132675303136766739479730 120251720365585132675303234412112638095 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_538 :
    ValidLogNode (4235380257665606725260064886231636483706/100000000000000000000000000000000000:ℚ) 15
      120924769481830271936161100889412671008 120924769481830271936161198898794360269 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_539 :
    ValidLogNode (4320087862818918859765266183956269213380/100000000000000000000000000000000000:ℚ) 15
      121600325295802401501297671467895863661 121600325295802401501297769841963309341 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_540 :
    ValidLogNode (4406489620075297236960571507635394597647/100000000000000000000000000000000000:ℚ) 15
      122278392466790976743025634016048693610 122278392466790976743025732755479121211 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_541 :
    ValidLogNode (4494619412476803181699782937788102489599/100000000000000000000000000000000000:ℚ) 15
      122958975654085453033657774047730796756 122958975654085453033657873153201430775 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_542 :
    ValidLogNode (4584511800726339245333778596543864539390/100000000000000000000000000000000000:ℚ) 15
      123642079516975285745506877076801807994 123642079516975285745506976548989873954 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_543 :
    ValidLogNode (4676202036740866030240454168474741830177/100000000000000000000000000000000000:ℚ) 15
      124327708714749930250885728617121363244 124327708714749930250885828456704086310 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

#print axioms log_receipt_node_536
#print axioms log_receipt_node_537
#print axioms log_receipt_node_538
#print axioms log_receipt_node_539
#print axioms log_receipt_node_540
#print axioms log_receipt_node_541
#print axioms log_receipt_node_542
#print axioms log_receipt_node_543
end GPT6WitnessBridge
