import RationalLogCore
/-! Original E2605 617-panel witness: exact rational log cube.
    Chunk 23, nodes 184 through 191.
    Every proposition is proved by norm_num over ℚ, NOT assumed.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem log_receipt_node_184 :
    ValidLogNode (3823240377874149926256679828645269276/100000000000000000000000000000000000:ℚ) 5
      4837510383233273997768284639741544410 4837510383233273997768288461097461859 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_185 :
    ValidLogNode (3899705185431632924781813425218174661/100000000000000000000000000000000000:ℚ) 5
      4916812266311953323429861408268510997 4916812266311953323429865271273776632 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_186 :
    ValidLogNode (3977699289140265583277449693722538154/100000000000000000000000000000000000:ℚ) 5
      4996976117939876526956758240603413028 4996976117939876526956762145483768655 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_187 :
    ValidLogNode (4057253274923070894942998687596988917/100000000000000000000000000000000000:ℚ) 5
      5078006597406498980661760650605886117 5078006597406498980661764597587073419 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_188 :
    ValidLogNode (4138398340421532312841858661348928695/100000000000000000000000000000000000:ℚ) 5
      5159908364001276056857654152135565873 5159908364001276056857658141443326534 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_189 :
    ValidLogNode (4221166307229962959098695834575907268/100000000000000000000000000000000000:ℚ) 5
      5242686077013663127857224259052087793 5242686077013663127857228290912163619 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_190 :
    ValidLogNode (4305589633374562218280669751267425413/100000000000000000000000000000000000:ℚ) 5
      5326344395733115565973256485215087485 5326344395733115565973260559853220160 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_191 :
    ValidLogNode (4391701426042053462646283146292773921/100000000000000000000000000000000000:ℚ) 5
      5410887979449088743518536344484200523 5410887979449088743518540462126131772 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

#print axioms log_receipt_node_184
#print axioms log_receipt_node_185
#print axioms log_receipt_node_186
#print axioms log_receipt_node_187
#print axioms log_receipt_node_188
#print axioms log_receipt_node_189
#print axioms log_receipt_node_190
#print axioms log_receipt_node_191
end GPT6WitnessBridge
