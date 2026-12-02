import RationalLogCore
/-! Original E2605 617-panel witness: exact rational log cube.
    Chunk 72, nodes 576 through 583.
    Every proposition is proved by norm_num over ℚ, NOT assumed.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem log_receipt_node_576 :
    ValidLogNode (8988742406206220973078394984610998858944/100000000000000000000000000000000000:ℚ) 16
      148400680161178026885757925016217911209 148400680161178026885758044849316290877 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_577 :
    ValidLogNode (9168517254330345392539962884303218836122/100000000000000000000000000000000000:ℚ) 16
      149174943022262218897255606659569508720 149174943022262218897255726909116221907 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_578 :
    ValidLogNode (9351887599416952300390762141989283212844/100000000000000000000000000000000000:ℚ) 16
      149951894293362160733230529799211965794 149951894293362160733230650465929386410 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_579 :
    ValidLogNode (9538925351405291346398577384829068877100/100000000000000000000000000000000000:ℚ) 16
      150731538633767307765995479949004918405 150731538633767307765995601033615420365 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_580 :
    ValidLogNode (9729703858433397173326548932525650254642/100000000000000000000000000000000000:ℚ) 16
      151513880702767115367863242622808002511 151513880702767115367863364126033958544 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_581 :
    ValidLogNode (9924297935602065116793079911176163259734/100000000000000000000000000000000000:ℚ) 16
      152298925159651038911146603334480852508 152298925159651038911146725257044636926 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_582 :
    ValidLogNode (10122783894314106419128941509399686524928/100000000000000000000000000000000000:ℚ) 16
      153086676663708533768158347597883103145 153086676663708533768158469940507091470 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_583 :
    ValidLogNode (10325239572200388547511520339587680255426/100000000000000000000000000000000000:ℚ) 16
      153877139874229055311211260926874374006 153877139874229055311211383690280956952 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

#print axioms log_receipt_node_576
#print axioms log_receipt_node_577
#print axioms log_receipt_node_578
#print axioms log_receipt_node_579
#print axioms log_receipt_node_580
#print axioms log_receipt_node_581
#print axioms log_receipt_node_582
#print axioms log_receipt_node_583
end GPT6WitnessBridge
