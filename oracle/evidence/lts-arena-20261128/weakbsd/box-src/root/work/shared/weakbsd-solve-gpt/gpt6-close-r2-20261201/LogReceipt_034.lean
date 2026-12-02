import RationalLogCore
/-! Original E2605 617-panel witness: exact rational log cube.
    Chunk 34, nodes 272 through 279.
    Every proposition is proved by norm_num over ℚ, NOT assumed.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem log_receipt_node_272 :
    ValidLogNode (21839702556297975714528717953707434347/100000000000000000000000000000000000:ℚ) 7
      15626983488337355240263390103817249483 15626983488337355240263401794720140258 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_273 :
    ValidLogNode (22276496607423935228819292312781583033/100000000000000000000000000000000000:ℚ) 7
      15799974363784661031416079517596625242 15799974363784661031416091294664654886 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_274 :
    ValidLogNode (22722026539572413933395678159037214693/100000000000000000000000000000000000:ℚ) 7
      15974237225253283463959214214559204345 15974237225253283463959226078291840866 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_275 :
    ValidLogNode (23176467070363862212063591722217958986/100000000000000000000000000000000000:ℚ) 7
      16149776732032677910205579707883149107 16149776732032677910205591659463882761 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_276 :
    ValidLogNode (23639996411771139456304863556662318165/100000000000000000000000000000000000:ℚ) 7
      16326597543412299742467961508434578572 16326597543412299742467973552052420034 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_277 :
    ValidLogNode (24112796340006562245430960827795564528/100000000000000000000000000000000000:ℚ) 7
      16504704318681604333059145117616366396 16504704318681604333059157269970534089 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_278 :
    ValidLogNode (24595052266806693490339580044351475818/100000000000000000000000000000000000:ℚ) 7
      16684101717130047054291916000025588223 16684101717130047054291928327303566220 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_279 :
    ValidLogNode (25086953312142827360146371645238505334/100000000000000000000000000000000000:ℚ) 7
      16864794398047083278479059483831306038 16864794398047083278479072238818027551 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

#print axioms log_receipt_node_272
#print axioms log_receipt_node_273
#print axioms log_receipt_node_274
#print axioms log_receipt_node_275
#print axioms log_receipt_node_276
#print axioms log_receipt_node_277
#print axioms log_receipt_node_278
#print axioms log_receipt_node_279
end GPT6WitnessBridge
