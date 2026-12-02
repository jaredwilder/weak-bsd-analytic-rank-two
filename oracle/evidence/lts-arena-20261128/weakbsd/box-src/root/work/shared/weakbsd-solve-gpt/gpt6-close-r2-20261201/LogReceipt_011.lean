import RationalLogCore
/-! Original E2605 617-panel witness: exact rational log cube.
    Chunk 11, nodes 88 through 95.
    Every proposition is proved by norm_num over ℚ, NOT assumed.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem log_receipt_node_088 :
    ValidLogNode (571235402374610406713619324926264369/100000000000000000000000000000000000:ℚ) 2
      529195883955246789761616477664619696 529195883955246789761616827293403077 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_089 :
    ValidLogNode (582660110422102614847891711424789656/100000000000000000000000000000000000:ℚ) 2
      547442438010727328681819663021679089 547442438010727328681820020641719528 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_090 :
    ValidLogNode (594313312630544667144849545653285449/100000000000000000000000000000000000:ℚ) 2
      566103668827736003439933581796446263 566103668827736003439933947498040450 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_091 :
    ValidLogNode (606199578883155560487746536566351157/100000000000000000000000000000000000:ℚ) 2
      585184235695728186348743747848556793 585184235695728186348744121722001429 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_092 :
    ValidLogNode (618323570460818671697501467297678180/100000000000000000000000000000000000:ℚ) 2
      604688797904159249721035675037646192 604688797904159249721036057173238014 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_093 :
    ValidLogNode (630690041870035045131451496643631743/100000000000000000000000000000000000:ℚ) 2
      624622014742484565869594877223349608 624622014742484565869595267711385790 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_094 :
    ValidLogNode (643303842707435746034080526576504377/100000000000000000000000000000000000:ℚ) 2
      644988545500159507107206868265299572 644988545500159507107207267196080338 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_095 :
    ValidLogNode (656169919561584460954762137108034464/100000000000000000000000000000000000:ℚ) 2
      665793049466639445746657162023111044 665793049466639445746657569486957286 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

#print axioms log_receipt_node_088
#print axioms log_receipt_node_089
#print axioms log_receipt_node_090
#print axioms log_receipt_node_091
#print axioms log_receipt_node_092
#print axioms log_receipt_node_093
#print axioms log_receipt_node_094
#print axioms log_receipt_node_095
end GPT6WitnessBridge
