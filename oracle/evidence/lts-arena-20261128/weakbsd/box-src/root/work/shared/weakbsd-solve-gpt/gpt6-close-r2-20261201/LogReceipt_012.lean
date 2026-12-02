import RationalLogCore
/-! Original E2605 617-panel witness: exact rational log cube.
    Chunk 12, nodes 96 through 103.
    Every proposition is proved by norm_num over ℚ, NOT assumed.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem log_receipt_node_096 :
    ValidLogNode (669293317952816150173857379850195153/100000000000000000000000000000000000:ℚ) 2
      687040185931379754100731272356291742 687040185931379754100731688443652557 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_097 :
    ValidLogNode (682679184311872473177334527447199056/100000000000000000000000000000000000:ℚ) 2
      708734614183835804482214713123742325 708734614183835804482215137925803919 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_098 :
    ValidLogNode (696332767998109922640881217996143037/100000000000000000000000000000000000:ℚ) 2
      730880993513462969203892998181163027 730880993513462969203893431793059671 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_099 :
    ValidLogNode (710259423358072121093698842356065897/100000000000000000000000000000000000:ℚ) 2
      753483983209716620578551641368463227 753483983209716620578552083905124062 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_100 :
    ValidLogNode (724464611825233563515572819203187214/100000000000000000000000000000000000:ℚ) 2
      776548242562052130918976156452317396 776548242562052130918976608121980394 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_101 :
    ValidLogNode (738953904061738234785884275587250958/100000000000000000000000000000000000:ℚ) 2
      800078430859924872537952056878877405 800078430859924872537952518304922412 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_102 :
    ValidLogNode (753732982142972999481601961098995977/100000000000000000000000000000000000:ℚ) 2
      824079207392790217748264854765759233 824079207392790217748265328321059670 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_103 :
    ValidLogNode (768807641785832459471234000320975896/100000000000000000000000000000000000:ℚ) 2
      848555231450103538862700056998587617 848555231450103538862700552061977911 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

#print axioms log_receipt_node_096
#print axioms log_receipt_node_097
#print axioms log_receipt_node_098
#print axioms log_receipt_node_099
#print axioms log_receipt_node_100
#print axioms log_receipt_node_101
#print axioms log_receipt_node_102
#print axioms log_receipt_node_103
end GPT6WitnessBridge
