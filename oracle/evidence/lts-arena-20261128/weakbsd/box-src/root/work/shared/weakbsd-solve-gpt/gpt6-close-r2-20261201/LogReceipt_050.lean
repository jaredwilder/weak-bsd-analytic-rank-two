import RationalLogCore
/-! Original E2605 617-panel witness: exact rational log cube.
    Chunk 50, nodes 400 through 407.
    Every proposition is proved by norm_num over ℚ, NOT assumed.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem log_receipt_node_400 :
    ValidLogNode (275466445285357651215711136796991529449/100000000000000000000000000000000000:ℚ) 11
      49699087523971336378814463241842352408 49699087523971336378814502972385917113 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_401 :
    ValidLogNode (280975774191064804240025359532931360037/100000000000000000000000000000000000:ℚ) 11
      50072763314840438426264805505656777233 50072763314840438426264845435101375842 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_402 :
    ValidLogNode (286595289674886100324825866723589987237/100000000000000000000000000000000000:ℚ) 11
      50448307480781144771142138826690846682 50448307480781144771142178955533110809 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_403 :
    ValidLogNode (292327195468383822331322384058061786981/100000000000000000000000000000000000:ℚ) 11
      50825724681082910785759248718804196521 50825724681082910785759289047540757769 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_404 :
    ValidLogNode (298173739377751498777948831739223022720/100000000000000000000000000000000000:ℚ) 11
      51205019575035191842428920695856461947 51205019575035191842428961224983952301 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_405 :
    ValidLogNode (304137214165306528753507808374007483174/100000000000000000000000000000000000:ℚ) 11
      51586196821927443313463940271707278725 51586196821927443313463981001722330164 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_406 :
    ValidLogNode (310219958448612659328577964541487632837/100000000000000000000000000000000000:ℚ) 11
      51969261081049120571177092960216282409 51969261081049120571177133891615526552 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_407 :
    ValidLogNode (316424357617584912515149523832317385493/100000000000000000000000000000000000:ℚ) 11
      52354217011689678987881164275243107426 52354217011689678987881205408523177223 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

#print axioms log_receipt_node_400
#print axioms log_receipt_node_401
#print axioms log_receipt_node_402
#print axioms log_receipt_node_403
#print axioms log_receipt_node_404
#print axioms log_receipt_node_405
#print axioms log_receipt_node_406
#print axioms log_receipt_node_407
end GPT6WitnessBridge
