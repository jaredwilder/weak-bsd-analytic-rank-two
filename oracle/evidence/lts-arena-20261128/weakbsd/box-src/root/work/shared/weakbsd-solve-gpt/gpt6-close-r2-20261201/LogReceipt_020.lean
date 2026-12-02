import RationalLogCore
/-! Original E2605 617-panel witness: exact rational log cube.
    Chunk 20, nodes 160 through 167.
    Every proposition is proved by norm_num over ℚ, NOT assumed.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem log_receipt_node_160 :
    ValidLogNode (2376990696479787607146459385416944868/100000000000000000000000000000000000:ℚ) 4
      3180741601534165528244125877514848204 3180741601534165528244128189110110184 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_161 :
    ValidLogNode (2424530510409383359289388573125283765/100000000000000000000000000000000000:ℚ) 4
      3240754026267603478973675279753153780 3240754026267603478973677620333653225 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_162 :
    ValidLogNode (2473021120617571026475176344587789440/100000000000000000000000000000000000:ℚ) 4
      3301516596603356372061692413213070002 3301516596603356372061694782959400508 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_163 :
    ValidLogNode (2522481543029922447004679871479545228/100000000000000000000000000000000000:ℚ) 4
      3363033971830879579820962791754231184 3363033971830879579820965190846987544 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_164 :
    ValidLogNode (2572931173890520895944773468909136132/100000000000000000000000000000000000:ℚ) 4
      3425310811239628474564271929236263735 3425310811239628474564274357856049967 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_165 :
    ValidLogNode (2624389797368331313863668938287318854/100000000000000000000000000000000000:ℚ) 4
      3488351774119058428604405339518742017 3488351774119058428604407797846223509 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_166 :
    ValidLogNode (2676877593315697940140942317053065231/100000000000000000000000000000000000:ℚ) 4
      3552161519758624814254148536460924887 3552161519758624814254151024677144760 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_167 :
    ValidLogNode (2730415145182011898943761163394126535/100000000000000000000000000000000000:ℚ) 4
      3616744707447783003826287033920301788 3616744707447783003826289552208455759 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

#print axioms log_receipt_node_160
#print axioms log_receipt_node_161
#print axioms log_receipt_node_162
#print axioms log_receipt_node_163
#print axioms log_receipt_node_164
#print axioms log_receipt_node_165
#print axioms log_receipt_node_166
#print axioms log_receipt_node_167
end GPT6WitnessBridge
