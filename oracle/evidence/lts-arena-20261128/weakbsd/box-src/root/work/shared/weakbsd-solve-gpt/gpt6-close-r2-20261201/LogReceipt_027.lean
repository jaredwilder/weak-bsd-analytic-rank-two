import RationalLogCore
/-! Original E2605 617-panel witness: exact rational log cube.
    Chunk 27, nodes 216 through 223.
    Every proposition is proved by norm_num over ℚ, NOT assumed.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem log_receipt_node_216 :
    ValidLogNode (7205051685463895623125577440789572363/100000000000000000000000000000000000:ℚ) 6
      7825817117874622511553640577027115840 7825817117874622511553646896350663244 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_217 :
    ValidLogNode (7349152719173173535588088989605363810/100000000000000000000000000000000000:ℚ) 6
      7935013002098970596047074252060114005 7935013002098970596047080630031361514 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_218 :
    ValidLogNode (7496135773556637006299850769397471086/100000000000000000000000000000000000:ℚ) 6
      8045219952135134472414964434364456947 8045219952135134472414970871254294574 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_219 :
    ValidLogNode (7646058489027769746425847784785420507/100000000000000000000000000000000000:ℚ) 6
      8156442627272569512970096637799780121 8156442627272569512970103133879098045 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_220 :
    ValidLogNode (7798979658808325141354364740481128917/100000000000000000000000000000000000:ℚ) 6
      8268685686800731090025256376225719160 8268685686800731090025262931765407393 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_221 :
    ValidLogNode (7954959251984491644181452035290751495/100000000000000000000000000000000000:ℚ) 6
      8381953790009074575893229163501909686 8381953790009074575893235778772858249 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_222 :
    ValidLogNode (8114058437024181477065081075996566524/100000000000000000000000000000000000:ℚ) 6
      8496251596187055342886800513487987168 8496251596187055342886807188761086240 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_223 :
    ValidLogNode (8276339605764665106606382697516497854/100000000000000000000000000000000000:ℚ) 6
      8611583764624128763318755940043587229 8611583764624128763318762675589726820 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

#print axioms log_receipt_node_216
#print axioms log_receipt_node_217
#print axioms log_receipt_node_218
#print axioms log_receipt_node_219
#print axioms log_receipt_node_220
#print axioms log_receipt_node_221
#print axioms log_receipt_node_222
#print axioms log_receipt_node_223
end GPT6WitnessBridge
