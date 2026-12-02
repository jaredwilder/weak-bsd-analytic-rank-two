import RationalLogCore
/-! Original E2605 617-panel witness: exact rational log cube.
    Chunk 64, nodes 512 through 519.
    Every proposition is proved by norm_num over ℚ, NOT assumed.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem log_receipt_node_512 :
    ValidLogNode (2530975505365886915539998309330717371796/100000000000000000000000000000000000:ℚ) 14
      104226540799071536029503509687671821351 104226540799071536029503592535246011654 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_513 :
    ValidLogNode (2581595015473204653850798275517331719231/100000000000000000000000000000000000:ℚ) 14
      104838436741214913685051604442502673627 104838436741214913685051687614016254198 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_514 :
    ValidLogNode (2633226915782668746927814241027678353615/100000000000000000000000000000000000:ℚ) 14
      105452722898848897337058667806697469065 105452722898848897337058751302782615375 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_515 :
    ValidLogNode (2685891454098322121866370525848231920687/100000000000000000000000000000000000:ℚ) 14
      106069403931262942357837485294115278878 106069403931262942357837569115404732311 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_516 :
    ValidLogNode (2739609283180288564303697936365196559100/100000000000000000000000000000000000:ℚ) 14
      106688484497746504119700842418612290393 106688484497746504119700926565742249701 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_517 :
    ValidLogNode (2794401468843894335589771895092500490282/100000000000000000000000000000000000:ℚ) 14
      107309969257589037994961524694028618926 107309969257589037994961609167654861714 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_518 :
    ValidLogNode (2850289498220772222301567332994350500087/100000000000000000000000000000000000:ℚ) 14
      107933862870079999355932317634120942232 107933862870079999355932402435002536195 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_519 :
    ValidLogNode (2907295288185187666747598679654237510088/100000000000000000000000000000000000:ℚ) 14
      108560169994508843574926006752240562530 108560169994508843574926091881646675877 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

#print axioms log_receipt_node_512
#print axioms log_receipt_node_513
#print axioms log_receipt_node_514
#print axioms log_receipt_node_515
#print axioms log_receipt_node_516
#print axioms log_receipt_node_517
#print axioms log_receipt_node_518
#print axioms log_receipt_node_519
end GPT6WitnessBridge
