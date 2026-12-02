import RationalLogCore
/-! Original E2605 617-panel witness: exact rational log cube.
    Chunk 51, nodes 408 through 415.
    Every proposition is proved by norm_num over ℚ, NOT assumed.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem log_receipt_node_408 :
    ValidLogNode (322752844769936610765452514308963733202/100000000000000000000000000000000000:ℚ) 11
      52741069273138573935888939730647381871 52741069273138573935888981066304917944 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_409 :
    ValidLogNode (329207901665335342980761564595143007866/100000000000000000000000000000000000:ℚ) 11
      53129822524685260787513204840288686688 53129822524685260787513246378820384102 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_410 :
    ValidLogNode (335792059698642049840376795887045868023/100000000000000000000000000000000000:ℚ) 11
      53520481425619194915066745118026294027 53520481425619194915066786859929212452 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_411 :
    ValidLogNode (342507900892614890837184331804786785383/100000000000000000000000000000000000:ℚ) 11
      53913050635229831690862346077717617837 53913050635229831690862388023491044343 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_412 :
    ValidLogNode (349358058910467188653928018440882521090/100000000000000000000000000000000000:ℚ) 11
      54307534812806626487212793233209712575 54307534812806626487212835383365553401 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_413 :
    ValidLogNode (356345220088676532427006578809700171511/100000000000000000000000000000000000:ℚ) 11
      54703938617639034676430872098295824301 54703938617639034676430914453412589347 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_414 :
    ValidLogNode (363472124490450063075546710385894174941/100000000000000000000000000000000000:ℚ) 11
      55102266709016511630829368186507641114 55102266709016511630829410747492928755 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_415 :
    ValidLogNode (370741566980259064337057644593612058439/100000000000000000000000000000000000:ℚ) 11
      55502523746228512722721067010181632601 55502523746228512722721109779471900170 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

#print axioms log_receipt_node_408
#print axioms log_receipt_node_409
#print axioms log_receipt_node_410
#print axioms log_receipt_node_411
#print axioms log_receipt_node_412
#print axioms log_receipt_node_413
#print axioms log_receipt_node_414
#print axioms log_receipt_node_415
end GPT6WitnessBridge
