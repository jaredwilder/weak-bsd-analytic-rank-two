import RationalLogCore
/-! Original E2605 617-panel witness: exact rational log cube.
    Chunk 21, nodes 168 through 175.
    Every proposition is proved by norm_num over ℚ, NOT assumed.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem log_receipt_node_168 :
    ValidLogNode (2785023448085652136922636386662009065/100000000000000000000000000000000000:ℚ) 4
      3682105996475988369633606345745113787 3682105996475988369633608894299828854 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_169 :
    ValidLogNode (2840723917047365179661089114395249246/100000000000000000000000000000000000:ℚ) 4
      3748250046132696283988891985738362660 3748250046132696283988894564811096886 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_170 :
    ValidLogNode (2897538395388312483254310896683154230/100000000000000000000000000000000000:ℚ) 4
      3815181515707362119204929467495014434 3815181515707362119204932077602885546 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_171 :
    ValidLogNode (2955489163296078732919397114616817314/100000000000000000000000000000000000:ℚ) 4
      3882905064489441247594504303707144880 3882905064489441247594506946539513570 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_172 :
    ValidLogNode (3014598946562000307577785056909153660/100000000000000000000000000000000000:ℚ) 4
      3951425351768389041470402003355290122 3951425351768389041470404685501554863 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_173 :
    ValidLogNode (3074890925493240313729340758047336733/100000000000000000000000000000000000:ℚ) 4
      4020747036833660873145408060922268792 4020747036833660873145410808437440217 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_174 :
    ValidLogNode (3136388744003105120003927573208283467/100000000000000000000000000000000000:ℚ) 4
      4090874778974712114932307916921224020 4090874778974712114932310829565071120 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_175 :
    ValidLogNode (3199116518883167222404006124672449136/100000000000000000000000000000000000:ℚ) 4
      4161813237480998139143886819878325751 4161813237480998139143890264123187009 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

#print axioms log_receipt_node_168
#print axioms log_receipt_node_169
#print axioms log_receipt_node_170
#print axioms log_receipt_node_171
#print axioms log_receipt_node_172
#print axioms log_receipt_node_173
#print axioms log_receipt_node_174
#print axioms log_receipt_node_175
end GPT6WitnessBridge
