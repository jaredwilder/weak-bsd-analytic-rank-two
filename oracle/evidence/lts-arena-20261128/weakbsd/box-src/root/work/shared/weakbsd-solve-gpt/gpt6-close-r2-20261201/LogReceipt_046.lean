import RationalLogCore
/-! Original E2605 617-panel witness: exact rational log cube.
    Chunk 46, nodes 368 through 375.
    Every proposition is proved by norm_num over ℚ, NOT assumed.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem log_receipt_node_368 :
    ValidLogNode (146171669870072727169963596672506304957/100000000000000000000000000000000000:ℚ) 10
      38700083065866191982146277117932358002 38700083065866191982146307688779697243 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_369 :
    ValidLogNode (149095103267474181713362868605956431056/100000000000000000000000000000000000:ℚ) 10
      39016430959276393093083656885162106509 39016430959276393093083687622381097088 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_370 :
    ValidLogNode (152077005332823665347630125978075559677/100000000000000000000000000000000000:ℚ) 10
      39334498130495626587438891266148090415 39334498130495626587438922170190215618 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_371 :
    ValidLogNode (155118545439480138654582728497637070870/100000000000000000000000000000000000:ℚ) 10
      39654289238813347837524765774749945284 39654289238813347837524796846066688562 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_372 :
    ValidLogNode (158220916348269741427674383067589812287/100000000000000000000000000000000000:ℚ) 10
      39975808943519012215654065924827305717 39975808943519012215654097163870151665 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_373 :
    ValidLogNode (161385334675235136256227870728941608532/100000000000000000000000000000000000:ℚ) 10
      40299061903902075094139577230239801043 40299061903902075094139608637460240162 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_374 :
    ValidLogNode (164613041368739838981352428143520440702/100000000000000000000000000000000000:ℚ) 10
      40624052779251991845294085204847020822 40624052779251991845294116780696589957 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_375 :
    ValidLogNode (167905302196114635760979476706390849516/100000000000000000000000000000000000:ℚ) 10
      40950786228858217841430375362508294863 40950786228858217841430407107438837456 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

#print axioms log_receipt_node_368
#print axioms log_receipt_node_369
#print axioms log_receipt_node_370
#print axioms log_receipt_node_371
#print axioms log_receipt_node_372
#print axioms log_receipt_node_373
#print axioms log_receipt_node_374
#print axioms log_receipt_node_375
end GPT6WitnessBridge
