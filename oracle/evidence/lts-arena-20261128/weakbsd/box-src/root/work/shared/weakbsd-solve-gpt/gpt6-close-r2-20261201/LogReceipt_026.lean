import RationalLogCore
/-! Original E2605 617-panel witness: exact rational log cube.
    Chunk 26, nodes 208 through 215.
    Every proposition is proved by norm_num over ℚ, NOT assumed.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem log_receipt_node_208 :
    ValidLogNode (6149442237470519127599904594331995557/100000000000000000000000000000000000:ℚ) 5
      6988089298570561665552344682725151348 6988089298570561665552349630805006794 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_209 :
    ValidLogNode (6272431082219929510151902686218635468/100000000000000000000000000000000000:ℚ) 5
      7089364390720776818310404616602500572 7089364390720776818310409803945048548 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_210 :
    ValidLogNode (6397879703864328100354940739943008177/100000000000000000000000000000000000:ℚ) 5
      7191613274367164784440636424712138859 7191613274367164784440642376405068042 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_211 :
    ValidLogNode (6525837297941614662362039554741868340/100000000000000000000000000000000000:ℚ) 6
      7294840608799180936255826825845050617 7294840608799180936255832855993448547 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_212 :
    ValidLogNode (6656354043900446955609280345836705706/100000000000000000000000000000000000:ℚ) 6
      7399051053306280646068760672415858839 7399051053306280646068766759857506475 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_213 :
    ValidLogNode (6789481124778455894721465952753439820/100000000000000000000000000000000000:ℚ) 6
      7504249267177919286192223456959833860 7504249267177919286192229601965621376 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_214 :
    ValidLogNode (6925270747274025012615895271808508616/100000000000000000000000000000000000:ℚ) 6
      7610439909703552228939000693336611313 7610439909703552228939006896177428721 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_215 :
    ValidLogNode (7063776162219505512868213177244678788/100000000000000000000000000000000000:ℚ) 6
      7717627640172634846621877895405826817 7717627640172634846621884156352564134 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

#print axioms log_receipt_node_208
#print axioms log_receipt_node_209
#print axioms log_receipt_node_210
#print axioms log_receipt_node_211
#print axioms log_receipt_node_212
#print axioms log_receipt_node_213
#print axioms log_receipt_node_214
#print axioms log_receipt_node_215
end GPT6WitnessBridge
