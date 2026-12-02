import RationalLogCore
/-! Original E2605 617-panel witness: exact rational log cube.
    Chunk 1, nodes 8 through 15.
    Every proposition is proved by norm_num over ℚ, NOT assumed.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem log_receipt_node_008 :
    ValidLogNode (117165938100226560000000000000000000/100000000000000000000000000000000000:ℚ) 0
      397592700191770691030516022235528 397592700191770691030516022235529 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_009 :
    ValidLogNode (119509256862231091200000000000000000/100000000000000000000000000000000000:ℚ) 0
      566103668827736003439933945722070 566103668827736003439933945722072 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_010 :
    ValidLogNode (121899441999475713024000000000000000/100000000000000000000000000000000000:ℚ) 0
      776548242562052130918976605928766 776548242562052130918976605928767 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_011 :
    ValidLogNode (124337430839465227284480000000000000/100000000000000000000000000000000000:ℚ) 0
      1033585710850091386253157862491188 1033585710850091386253157862491189 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_012 :
    ValidLogNode (126824179456254531830169600000000000/100000000000000000000000000000000000:ℚ) 0
      1341875363147226082227991575044908 1341875363147226082227991575044909 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_013 :
    ValidLogNode (129360663045379622466772992000000000/100000000000000000000000000000000000:ℚ) 0
      1706076488908828531628991603225500 1706076488908828531628991603225501 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_014 :
    ValidLogNode (131947876306287214916108451840000000/100000000000000000000000000000000000:ℚ) 0
      2130848377590271047241671806668535 2130848377590271047241671806668536 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_015 :
    ValidLogNode (134586833832412959214430620876800000/100000000000000000000000000000000000:ℚ) 0
      2620850318646925941851546045009587 2620850318646925941851546045009588 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

#print axioms log_receipt_node_008
#print axioms log_receipt_node_009
#print axioms log_receipt_node_010
#print axioms log_receipt_node_011
#print axioms log_receipt_node_012
#print axioms log_receipt_node_013
#print axioms log_receipt_node_014
#print axioms log_receipt_node_015
end GPT6WitnessBridge
