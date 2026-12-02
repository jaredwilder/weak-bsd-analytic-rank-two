import RationalLogCore
/-! Original E2605 617-panel witness: exact rational log cube.
    Chunk 54, nodes 432 through 439.
    Every proposition is proved by norm_num over ℚ, NOT assumed.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem log_receipt_node_432 :
    ValidLogNode (519127697902061231073453325618728683767/100000000000000000000000000000000000:ℚ) 12
      62606536942996980092429124616216930462 62606536942996980092429175170805309225 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_433 :
    ValidLogNode (529510251860102455694922392131103257442/100000000000000000000000000000000000:ℚ) 12
      63042311743727284324684795566007396223 63042311743727284324684846354915685325 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_434 :
    ValidLogNode (540100456897304504808820839973725322590/100000000000000000000000000000000000:ℚ) 12
      63480104016791764768376594016480915833 63480104016791764768376645040250895644 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_435 :
    ValidLogNode (550902466035250594904997256773199829041/100000000000000000000000000000000000:ℚ) 12
      63919918421479876795817305481497125113 63919918421479876795817356740670575322 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_436 :
    ValidLogNode (561920515355955606803097201908663825621/100000000000000000000000000000000000:ℚ) 12
      64361759617081075779319715474915659167 64361759617081075779319766970034360135 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_437 :
    ValidLogNode (573158925663074718939159145946837102133/100000000000000000000000000000000000:ℚ) 12
      64805632262884817091196609510596153807 64805632262884817091196661242201885903 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_438 :
    ValidLogNode (584622104176336213317942328865773844175/100000000000000000000000000000000000:ℚ) 12
      65251541018180556103760773102398244826 65251541018180556103760825071032787729 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_439 :
    ValidLogNode (596314546259862937584301175443089321058/100000000000000000000000000000000000:ℚ) 12
      65699490542257748189324991764181567345 65699490542257748189325043970386701425 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

#print axioms log_receipt_node_432
#print axioms log_receipt_node_433
#print axioms log_receipt_node_434
#print axioms log_receipt_node_435
#print axioms log_receipt_node_436
#print axioms log_receipt_node_437
#print axioms log_receipt_node_438
#print axioms log_receipt_node_439
end GPT6WitnessBridge
