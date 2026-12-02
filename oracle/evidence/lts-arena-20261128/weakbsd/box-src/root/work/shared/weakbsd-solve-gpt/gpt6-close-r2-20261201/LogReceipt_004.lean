import RationalLogCore
/-! Original E2605 617-panel witness: exact rational log cube.
    Chunk 4, nodes 32 through 39.
    Every proposition is proved by norm_num over ℚ, NOT assumed.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem log_receipt_node_032 :
    ValidLogNode (188454059210112924676110564338741908/100000000000000000000000000000000000:ℚ) 0
      25445932812273324225953025044417224 25445932812273324225953025424609342 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_033 :
    ValidLogNode (192223140394315183169632775625516746/100000000000000000000000000000000000:ℚ) 0
      27906814192952467428835260630501743 27906814192952467428835262294420363 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_034 :
    ValidLogNode (196067603202201486833025431138027080/100000000000000000000000000000000000:ℚ) 0
      30521452125658896953639449620192206 30521452125658896953639456551128282 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_035 :
    ValidLogNode (199988955266245516569685939760787621/100000000000000000000000000000000000:ℚ) 0
      33294505899847985113151094559727056 33294505899847985113151122112981755 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_036 :
    ValidLogNode (203988734371570426901079658556003373/100000000000000000000000000000000000:ℚ) 1
      36230634804975104220155743412162567 36230634804975104220155772668290105 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_037 :
    ValidLogNode (208068509059001835439101251727123440/100000000000000000000000000000000000:ℚ) 1
      39334498130495626587438891266148082 39334498130495626587438922170190210 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_038 :
    ValidLogNode (212229879240181872147883276761665908/100000000000000000000000000000000000:ℚ) 1
      42610755165864924527786051881720693 42610755165864924527786084478825758 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_039 :
    ValidLogNode (216474476824985509590840942296899226/100000000000000000000000000000000000:ℚ) 1
      46064065200538370353982739118515975 46064065200538370353982773453832321 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

#print axioms log_receipt_node_032
#print axioms log_receipt_node_033
#print axioms log_receipt_node_034
#print axioms log_receipt_node_035
#print axioms log_receipt_node_036
#print axioms log_receipt_node_037
#print axioms log_receipt_node_038
#print axioms log_receipt_node_039
end GPT6WitnessBridge
