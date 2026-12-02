import RationalLogCore
/-! Original E2605 617-panel witness: exact rational log cube.
    Chunk 13, nodes 104 through 111.
    Every proposition is proved by norm_num over ℚ, NOT assumed.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem log_receipt_node_104 :
    ValidLogNode (784183794621549108660658680327395413/100000000000000000000000000000000000:ℚ) 2
      873511162321320208194043150828549982 873511162321320208194043703517244183 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_105 :
    ValidLogNode (799867470513980090833871853933943321/100000000000000000000000000000000000:ℚ) 2
      898951659295895598055079553103152748 898951659295895598055080297050557976 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_106 :
    ValidLogNode (815864819924259692650549291012622187/100000000000000000000000000000000000:ℚ) 3
      924881381663285080758595084051982268 924881381663285080758595844982188238 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_107 :
    ValidLogNode (832182116322744886503560276832874630/100000000000000000000000000000000000:ℚ) 3
      951304988712944028617375086667076340 951304988712944028617375862022178510 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_108 :
    ValidLogNode (848825758649199784233631482369532122/100000000000000000000000000000000000:ℚ) 3
      978227139734327813944205072128389396 978227139734327813944205862043832832 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_109 :
    ValidLogNode (865802273822183779918304112016922764/100000000000000000000000000000000000:ℚ) 3
      1005652494016891809051870554295557026 1005652494016891809051871358906786746 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_110 :
    ValidLogNode (883118319298627455516670194257261219/100000000000000000000000000000000000:ℚ) 3
      1033585710850091386253157047028214802 1033585710850091386253157866470675841 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_111 :
    ValidLogNode (900780685684600004627003598142406443/100000000000000000000000000000000000:ℚ) 3
      1062031449523381917860850064185998308 1062031449523381917860850898595135687 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

#print axioms log_receipt_node_104
#print axioms log_receipt_node_105
#print axioms log_receipt_node_106
#print axioms log_receipt_node_107
#print axioms log_receipt_node_108
#print axioms log_receipt_node_109
#print axioms log_receipt_node_110
#print axioms log_receipt_node_111
end GPT6WitnessBridge
