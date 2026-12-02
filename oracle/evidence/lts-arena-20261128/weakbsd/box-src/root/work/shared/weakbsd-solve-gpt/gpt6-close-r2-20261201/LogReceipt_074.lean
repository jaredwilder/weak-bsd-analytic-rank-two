import RationalLogCore
/-! Original E2605 617-panel witness: exact rational log cube.
    Chunk 74, nodes 592 through 599.
    Every proposition is proved by norm_num over ℚ, NOT assumed.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem log_receipt_node_592 :
    ValidLogNode (12339617081981693014637846495978322410649/100000000000000000000000000000000000:ℚ) 16
      161114104342510086502149698504614140468 161114104342510086502149825209590533574 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_593 :
    ValidLogNode (12586409423621326874930603425897888858861/100000000000000000000000000000000000:ℚ) 16
      161931940878580920382817505370520723771 161931940878580920382817632886433359961 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_594 :
    ValidLogNode (12838137612093753412429215494415846636038/100000000000000000000000000000000000:ℚ) 16
      162752540373298790044967120855372521089 162752540373298790044967250287290822908 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_595 :
    ValidLogNode (13094900364335628480677799804304163568758/100000000000000000000000000000000000:ℚ) 16
      163575907485953150860911327558360952576 163575907485953150860911462941151834721 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_596 :
    ValidLogNode (13356798371622341050291355800390246840133/100000000000000000000000000000000000:ℚ) 17
      164402046875833458202962919998732083583 164402046875833458202963056316755361370 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_597 :
    ValidLogNode (13623934339054787871297182916398051776935/100000000000000000000000000000000000:ℚ) 17
      165230963202229167443434679174431436816 165230963202229167443434815950281506675 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_598 :
    ValidLogNode (13896413025835883628723126574726012812473/100000000000000000000000000000000000:ℚ) 17
      166062661124429733954639390123569432365 166062661124429733954639527358013816161 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_599 :
    ValidLogNode (14174341286352601301297589106220533068722/100000000000000000000000000000000000:ℚ) 17
      166897145301724613108889838360005706240 166897145301724613108889976053811925814 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

#print axioms log_receipt_node_592
#print axioms log_receipt_node_593
#print axioms log_receipt_node_594
#print axioms log_receipt_node_595
#print axioms log_receipt_node_596
#print axioms log_receipt_node_597
#print axioms log_receipt_node_598
#print axioms log_receipt_node_599
end GPT6WitnessBridge
