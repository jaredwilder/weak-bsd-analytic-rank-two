import RationalLogCore
/-! Original E2605 617-panel witness: exact rational log cube.
    Chunk 16, nodes 128 through 135.
    Every proposition is proved by norm_num over ℚ, NOT assumed.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem log_receipt_node_128 :
    ValidLogNode (1261310425704129504822611571765539225/100000000000000000000000000000000000:ℚ) 3
      1628539699985492750460992522899421240 1628539699985492750460993632465148133 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_129 :
    ValidLogNode (1286536634218212094919063803200850009/100000000000000000000000000000000000:ℚ) 3
      1667007570277289126870325849707142948 1667007570277289126870326976677564456 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_130 :
    ValidLogNode (1312267366902576336817445079264867009/100000000000000000000000000000000000:ℚ) 3
      1706076488908828531628990464273021363 1706076488908828531628991608783627533 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_131 :
    ValidLogNode (1338512714240627863553793980850164349/100000000000000000000000000000000000:ℚ) 3
      1745751115169566337049771880456455934 1745751115169566337049773042642973585 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_132 :
    ValidLogNode (1365282968525440420824869860467167635/100000000000000000000000000000000000:ℚ) 3
      1786036108348957915445455612115732302 1786036108348957915445456792115242196 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_133 :
    ValidLogNode (1392588627895949229241367257676510987/100000000000000000000000000000000000:ℚ) 3
      1826936127736458639128827173103296914 1826936127736458639128828371060092237 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_134 :
    ValidLogNode (1420440400453868213826194602830041206/100000000000000000000000000000000000:ℚ) 3
      1868455832621523880412672077242942852 1868455832621523880412673293337284035 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_135 :
    ValidLogNode (1448849208462945578102718494886642030/100000000000000000000000000000000000:ℚ) 3
      1910599882293609011609775838226288656 1910599882293609011609777072807081770 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

#print axioms log_receipt_node_128
#print axioms log_receipt_node_129
#print axioms log_receipt_node_130
#print axioms log_receipt_node_131
#print axioms log_receipt_node_132
#print axioms log_receipt_node_133
#print axioms log_receipt_node_134
#print axioms log_receipt_node_135
end GPT6WitnessBridge
