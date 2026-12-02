import RationalLogCore
/-! Original E2605 617-panel witness: exact rational log cube.
    Chunk 65, nodes 520 through 527.
    Every proposition is proved by norm_num over ℚ, NOT assumed.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem log_receipt_node_520 :
    ValidLogNode (2965441193948891420082550653247322260289/100000000000000000000000000000000000:ℚ) 14
      109188895290165026024255377559887396429 109188895290165026024255463021455731977 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_521 :
    ValidLogNode (3024750017827869248484201666312268705494/100000000000000000000000000000000000:ℚ) 14
      109820043416338002076233215560581610951 109820043416338002076233301368330757013 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_522 :
    ValidLogNode (3085245018184426633453885699638514079603/100000000000000000000000000000000000:ℚ) 14
      110453619032317227103172306225268237526 110453619032317227103172392436315319287 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_523 :
    ValidLogNode (3146949918548115166122963413631284361195/100000000000000000000000000000000000:ℚ) 14
      111089626797392156477385434898536458257 111089626797392156477385521740043832860 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_524 :
    ValidLogNode (3209888916919077469445422681903910048418/100000000000000000000000000000000000:ℚ) 14
      111728071370852245571185386457888046121 111728071370852245571185474796480851255 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_525 :
    ValidLogNode (3274086695257459018834331135541988249386/100000000000000000000000000000000000:ℚ) 14
      112368957411986949756884944130898656530 112368957411986949756885037131357090364 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_526 :
    ValidLogNode (3339568429162608199211017758252828014373/100000000000000000000000000000000000:ℚ) 15
      113012289580085724406796900536938717958 113012289580085724406796994222914893866 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_527 :
    ValidLogNode (3406359797745860363195238113417884574660/100000000000000000000000000000000000:ℚ) 15
      113658072534438024893234037560437837810 113658072534438024893234131602973068033 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

#print axioms log_receipt_node_520
#print axioms log_receipt_node_521
#print axioms log_receipt_node_522
#print axioms log_receipt_node_523
#print axioms log_receipt_node_524
#print axioms log_receipt_node_525
#print axioms log_receipt_node_526
#print axioms log_receipt_node_527
end GPT6WitnessBridge
