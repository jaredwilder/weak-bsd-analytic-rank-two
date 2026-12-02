import RationalLogCore
/-! Original E2605 617-panel witness: exact rational log cube.
    Chunk 75, nodes 600 through 607.
    Every proposition is proved by norm_num over ℚ, NOT assumed.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem log_receipt_node_600 :
    ValidLogNode (14457828112079653327323540888344943730096/100000000000000000000000000000000000:ℚ) 17
      167734420393403260278498809397599893151 167734420393403260278498947551535470391 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_601 :
    ValidLogNode (14746984674321246393870011706111842604697/100000000000000000000000000000000000:ℚ) 17
      168574491058755130835779088750211629097 168574491058755130835779227365044085867 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_602 :
    ValidLogNode (15041924367807671321747411940234079456790/100000000000000000000000000000000000:ℚ) 17
      169417361957069680153043461931700550090 169417361957069680153043601008197408242 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_603 :
    ValidLogNode (15342762855163824748182360179038761045925/100000000000000000000000000000000000:ℚ) 17
      170263037747636363602604714455926290835 170263037747636363602604853994855072245 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_604 :
    ValidLogNode (15649618112267101243146007382619536266843/100000000000000000000000000000000000:ℚ) 17
      171111523089744636556775631836748487343 171111523089744636556775771838876713865 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_605 :
    ValidLogNode (15962610474512443268008927530271926992179/100000000000000000000000000000000000:ℚ) 17
      171962822642683954387868999588026775175 171962822642683954387869140054121969104 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_606 :
    ValidLogNode (16281862684002692133369106080877365532022/100000000000000000000000000000000000:ℚ) 17
      172816941065743772468197603223620790349 172816941065743772468197744154450472686 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_607 :
    ValidLogNode (16607499937682745976036488202494912842662/100000000000000000000000000000000000:ℚ) 17
      173673883018213546170074228257390167549 173673883018213546170074369653721860602 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

#print axioms log_receipt_node_600
#print axioms log_receipt_node_601
#print axioms log_receipt_node_602
#print axioms log_receipt_node_603
#print axioms log_receipt_node_604
#print axioms log_receipt_node_605
#print axioms log_receipt_node_606
#print axioms log_receipt_node_607
end GPT6WitnessBridge
