import RationalLogCore
/-! Original E2605 617-panel witness: exact rational log cube.
    Chunk 29, nodes 232 through 239.
    Every proposition is proved by norm_num over ℚ, NOT assumed.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem log_receipt_node_232 :
    ValidLogNode (9890991958243857673999344863032553880/100000000000000000000000000000000000:ℚ) 6
      9696888364977095383543248011512373101 9696888364977095383543255301705930976 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_233 :
    ValidLogNode (10088811797408734827479331760293204957/100000000000000000000000000000000000:ℚ) 6
      9822820416925140815562247466043152197 9822820416925140815562254819218654550 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_234 :
    ValidLogNode (10290588033356909524028918395499069056/100000000000000000000000000000000000:ℚ) 6
      9949838083316287996460271649599423791 9949838083316287996460279066027782139 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_235 :
    ValidLogNode (10496399794024047714509496763409050437/100000000000000000000000000000000000:ℚ) 6
      10077946023439992298550106076040700838 10077946023439992298550113555992949638 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_236 :
    ValidLogNode (10706327789904528668799686698677231445/100000000000000000000000000000000000:ℚ) 6
      10207148896585709094144536259225866567 10207148896585709094144543802973794664 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_237 :
    ValidLogNode (10920454345702619242175680432650776073/100000000000000000000000000000000000:ℚ) 6
      10337451362042893755556347713010284229 10337451362042893755556355320829965541 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_238 :
    ValidLogNode (11138863432616671627019194041303791594/100000000000000000000000000000000000:ℚ) 6
      10468858079101001655098325951230981880 10468858079101001655098333623421171051 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_239 :
    ValidLogNode (11361640701269005059559577922129867425/100000000000000000000000000000000000:ℚ) 6
      10601373707049488165083256487635600418 10601373707049488165083264224607436473 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

#print axioms log_receipt_node_232
#print axioms log_receipt_node_233
#print axioms log_receipt_node_234
#print axioms log_receipt_node_235
#print axioms log_receipt_node_236
#print axioms log_receipt_node_237
#print axioms log_receipt_node_238
#print axioms log_receipt_node_239
end GPT6WitnessBridge
