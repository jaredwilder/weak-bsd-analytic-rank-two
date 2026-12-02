import RationalLogCore
/-! Original E2605 617-panel witness: exact rational log cube.
    Chunk 25, nodes 200 through 207.
    Every proposition is proved by norm_num over ℚ, NOT assumed.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem log_receipt_node_200 :
    ValidLogNode (5248489737870863468339169441650317259/100000000000000000000000000000000000:ℚ) 5
      6212385940496417047351808354521044598 6212385940496417047351812869355684444 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_201 :
    ValidLogNode (5353459532628280737705952830483323604/100000000000000000000000000000000000:ℚ) 5
      6306038435097643096392767807130471005 6306038435097643096392772367227105359 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_202 :
    ValidLogNode (5460528723280846352460071887092990076/100000000000000000000000000000000000:ℚ) 5
      6400627446879398980303615545298227029 6400627446879398980303620150886383774 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_203 :
    ValidLogNode (5569739297746463279509273324834849877/100000000000000000000000000000000000:ℚ) 5
      6496157635131140071397137082867410082 6496157635131140071397141734193208726 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_204 :
    ValidLogNode (5681134083701392545099458791331546874/100000000000000000000000000000000000:ℚ) 5
      6592633659142321741986117933615617341 6592633659142321741986122631007501409 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_205 :
    ValidLogNode (5794756765375420396001447967158177811/100000000000000000000000000000000000:ℚ) 5
      6690060178202399364383343611019840173 6690060178202399364383348355190328876 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_206 :
    ValidLogNode (5910651900682928803921476926501341367/100000000000000000000000000000000000:ℚ) 5
      6788441851600828310901599627255004705 6788441851600828310901604420608083811 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_207 :
    ValidLogNode (6028864938696587379999906465031368194/100000000000000000000000000000000000:ℚ) 5
      6887783338627063953853671489154148500 6887783338627063953853676341150554846 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

#print axioms log_receipt_node_200
#print axioms log_receipt_node_201
#print axioms log_receipt_node_202
#print axioms log_receipt_node_203
#print axioms log_receipt_node_204
#print axioms log_receipt_node_205
#print axioms log_receipt_node_206
#print axioms log_receipt_node_207
end GPT6WitnessBridge
