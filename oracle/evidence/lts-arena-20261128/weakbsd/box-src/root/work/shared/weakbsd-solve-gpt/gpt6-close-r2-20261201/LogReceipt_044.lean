import RationalLogCore
/-! Original E2605 617-panel witness: exact rational log cube.
    Chunk 44, nodes 352 through 359.
    Every proposition is proved by norm_num over ℚ, NOT assumed.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem log_receipt_node_352 :
    ValidLogNode (106478141000473566460261529573559256103/100000000000000000000000000000000000:ℚ) 10
      33868536573135794544743449003641767539 33868536573135794544743476973944437089 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_353 :
    ValidLogNode (108607703820483037789466760165030441225/100000000000000000000000000000000000:ℚ) 10
      34158009684967408155533984835682187607 34158009684967408155534012965132773284 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_354 :
    ValidLogNode (110779857896892698545256095368331050049/100000000000000000000000000000000000:ℚ) 10
      34449127525976768192737807059724674052 34449127525976768192737835348774659021 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_355 :
    ValidLogNode (112995455054830552516161217275697671049/100000000000000000000000000000000000:ℚ) 10
      34741894755453330028667701189628862161 34741894755453330028667729638729730009 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_356 :
    ValidLogNode (115255364155927163566484441621211624469/100000000000000000000000000000000000:ℚ) 10
      35036316032686549035636452739254387644 35036316032686549035636481348857621978 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_357 :
    ValidLogNode (117560471439045706837814130453635856958/100000000000000000000000000000000000:ℚ) 10
      35332396016965880585956847222460886076 35332396016965880585956875993017970197 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_358 :
    ValidLogNode (119911680867826620974570413062708574097/100000000000000000000000000000000000:ℚ) 10
      35630139367580780051941670153107993185 35630139367580780051941699085070410386 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_359 :
    ValidLogNode (122309914485183153394061821323962745578/100000000000000000000000000000000000:ℚ) 10
      35929550743820702805903707045055344244 35929550743820702805903736138874578275 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

#print axioms log_receipt_node_352
#print axioms log_receipt_node_353
#print axioms log_receipt_node_354
#print axioms log_receipt_node_355
#print axioms log_receipt_node_356
#print axioms log_receipt_node_357
#print axioms log_receipt_node_358
#print axioms log_receipt_node_359
end GPT6WitnessBridge
