import RationalLogCore
/-! Original E2605 617-panel witness: exact rational log cube.
    Chunk 22, nodes 176 through 183.
    Every proposition is proved by norm_num over ℚ, NOT assumed.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem log_receipt_node_176 :
    ValidLogNode (3263098849260830566852086247165898118/100000000000000000000000000000000000:ℚ) 5
      4233567071641974318092931125455220650 4233567071641974318092934621743054382 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_177 :
    ValidLogNode (3328360826246047178189127972109216080/100000000000000000000000000000000000:ℚ) 5
      4306140940747096024092225882465583943 4306140940747096024092229418596832103 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_178 :
    ValidLogNode (3394928042770968121752910531551400401/100000000000000000000000000000000000:ℚ) 5
      4379539504085818629454556592406798175 4379539504085818629454560168607202449 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_179 :
    ValidLogNode (3462826603626387484187968742182428409/100000000000000000000000000000000000:ℚ) 5
      4453767420947597506492708769138498844 4453767420947597506492712385633801035 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_180 :
    ValidLogNode (3532083135698915233871728117026076977/100000000000000000000000000000000000:ℚ) 5
      4528829350621888027519467926520321563 4528829350621888027519471583536263356 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_181 :
    ValidLogNode (3602724798412893538549162679366598516/100000000000000000000000000000000000:ℚ) 5
      4604729952398145564847619578411901902 4604729952398145564847623276174225023 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_182 :
    ValidLogNode (3674779294381151409320145932953930486/100000000000000000000000000000000000:ℚ) 5
      4681473885565825490789949238672875473 4681473885565825490789952977407321608 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_183 :
    ValidLogNode (3748274880268774437506548851613009095/100000000000000000000000000000000000:ℚ) 5
      4759065809414383177659242421162877772 4759065809414383177659246201095188720 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

#print axioms log_receipt_node_176
#print axioms log_receipt_node_177
#print axioms log_receipt_node_178
#print axioms log_receipt_node_179
#print axioms log_receipt_node_180
#print axioms log_receipt_node_181
#print axioms log_receipt_node_182
#print axioms log_receipt_node_183
end GPT6WitnessBridge
