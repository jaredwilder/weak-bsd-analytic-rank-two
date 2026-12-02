import RationalLogCore
/-! Original E2605 617-panel witness: exact rational log cube.
    Chunk 24, nodes 192 through 199.
    Every proposition is proved by norm_num over ℚ, NOT assumed.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem log_receipt_node_192 :
    ValidLogNode (4479535454562894531899208809218629399/100000000000000000000000000000000000:ℚ) 5
      5496321487451038032805849350719062523 5496321487451038032805853511590534029 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_193 :
    ValidLogNode (4569126163654152422537192985403001986/100000000000000000000000000000000000:ℚ) 5
      5582649579028418806147981017779308972 5582649579028418806147985222106062547 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_194 :
    ValidLogNode (4660508686927235470987936845111062025/100000000000000000000000000000000000:ℚ) 5
      5669876913470686435857716859524575484 5669876913470686435857721107532352811 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_195 :
    ValidLogNode (4753718860665780180407695582013283265/100000000000000000000000000000000000:ℚ) 5
      5758008150067296294247842389814497681 5758008150067296294247846681729040432 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_196 :
    ValidLogNode (4848793237879095784015849493653548930/100000000000000000000000000000000000:ℚ) 5
      5847047948107703753631143122508710995 5847047948107703753631147458555761039 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_197 :
    ValidLogNode (4945769102636677699696166483526619908/100000000000000000000000000000000000:ℚ) 5
      5937000966881364186320404571466850864 5937000966881364186320408951872150102 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_198 :
    ValidLogNode (5044684484689411253690089813197152306/100000000000000000000000000000000000:ℚ) 5
      6027871865677732964628412250548551007 6027871865677732964628416675537843247 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_199 :
    ValidLogNode (5145578174383199478763891609461095352/100000000000000000000000000000000000:ℚ) 5
      6119665303786265460867951673613433512 6119665303786265460867956143412476140 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

#print axioms log_receipt_node_192
#print axioms log_receipt_node_193
#print axioms log_receipt_node_194
#print axioms log_receipt_node_195
#print axioms log_receipt_node_196
#print axioms log_receipt_node_197
#print axioms log_receipt_node_198
#print axioms log_receipt_node_199
end GPT6WitnessBridge
