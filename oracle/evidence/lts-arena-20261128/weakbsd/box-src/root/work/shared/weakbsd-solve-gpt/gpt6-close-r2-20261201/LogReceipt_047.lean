import RationalLogCore
/-! Original E2605 617-panel witness: exact rational log cube.
    Chunk 47, nodes 376 through 383.
    Every proposition is proved by norm_num over ℚ, NOT assumed.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem log_receipt_node_376 :
    ValidLogNode (171263408240036928476199066240518666506/100000000000000000000000000000000000:ℚ) 10
      41279266912010208454861233217081390061 41279266912010208454861265131546623235 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_377 :
    ValidLogNode (174688676404837667045723047565329039836/100000000000000000000000000000000000:ℚ) 10
      41609499487997419057899444282415354465 41609499487997419057899476366879614561 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_378 :
    ValidLogNode (178182449932934420386637508516635620632/100000000000000000000000000000000000:ℚ) 10
      41941488616109305022857794072313940180 41941488616109305022857826327297627638 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_379 :
    ValidLogNode (181746098931593108794370258686968333044/100000000000000000000000000000000000:ℚ) 10
      42275238955635321722049068100360650101 42275238955635321722049100526661258631 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_380 :
    ValidLogNode (185381020910224970970257663860707699704/100000000000000000000000000000000000:ℚ) 10
      42610755165864924527786051879132221832 42610755165864924527786084478834939203 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_381 :
    ValidLogNode (189088641328429470389662817137921853698/100000000000000000000000000000000000:ℚ) 10
      42948041906087568812381530916862169309 42948041906087568812381563697700856258 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_382 :
    ValidLogNode (192870414154998059797456073480680290771/100000000000000000000000000000000000:ℚ) 10
      43287103835592709948148290704037424802 43287103835592709948148323697218884992 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_383 :
    ValidLogNode (196727822438098020993405194950293896586/100000000000000000000000000000000000:ℚ) 10
      43627945613669803307399116662241206241 43627945613669803307399149991671282426 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

#print axioms log_receipt_node_376
#print axioms log_receipt_node_377
#print axioms log_receipt_node_378
#print axioms log_receipt_node_379
#print axioms log_receipt_node_380
#print axioms log_receipt_node_381
#print axioms log_receipt_node_382
#print axioms log_receipt_node_383
end GPT6WitnessBridge
