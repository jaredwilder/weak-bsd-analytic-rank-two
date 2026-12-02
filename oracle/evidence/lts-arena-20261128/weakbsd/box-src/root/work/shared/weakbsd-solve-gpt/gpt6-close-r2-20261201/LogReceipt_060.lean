import RationalLogCore
/-! Original E2605 617-panel witness: exact rational log cube.
    Chunk 60, nodes 480 through 487.
    Every proposition is proved by norm_num over ℚ, NOT assumed.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem log_receipt_node_480 :
    ValidLogNode (1343019893534916400103538825214233666060/100000000000000000000000000000000000:ℚ) 13
      85880023241422469262591393517069014145 85880023241422469262591461131231220517 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_481 :
    ValidLogNode (1369880291405614728105609601718518339381/100000000000000000000000000000000000:ℚ) 13
      86417892392698891612603244111722295864 86417892392698891612603312007907918296 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_482 :
    ValidLogNode (1397277897233727022667721793752888706168/100000000000000000000000000000000000:ℚ) 13
      86958002662203348045064926872255568958 86958002662203348045064995051072237862 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_483 :
    ValidLogNode (1425223455178401563121076229627946480291/100000000000000000000000000000000000:ℚ) 13
      87500358709225293932289227312438530816 87500358709225293932289295774584104547 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_484 :
    ValidLogNode (1453727924281969594383497754220505409896/100000000000000000000000000000000000:ℚ) 13
      88044965193054184646588930945686711718 88044965193054184646588999692304698513 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_485 :
    ValidLogNode (1482802482767608986271167709304915518093/100000000000000000000000000000000000:ℚ) 13
      88591826772979475560276823283797914610 88591826772979475560276892318101359379 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_486 :
    ValidLogNode (1512458532422961165996591063491013828454/100000000000000000000000000000000000:ℚ) 13
      89140948108290622045665689831596302400 89140948108290622045665759165869922364 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_487 :
    ValidLogNode (1542707703071420389316522884760834105023/100000000000000000000000000000000000:ℚ) 13
      89692333858277079475068316065433747719 89692333858277079475068385749630808413 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

#print axioms log_receipt_node_480
#print axioms log_receipt_node_481
#print axioms log_receipt_node_482
#print axioms log_receipt_node_483
#print axioms log_receipt_node_484
#print axioms log_receipt_node_485
#print axioms log_receipt_node_486
#print axioms log_receipt_node_487
end GPT6WitnessBridge
