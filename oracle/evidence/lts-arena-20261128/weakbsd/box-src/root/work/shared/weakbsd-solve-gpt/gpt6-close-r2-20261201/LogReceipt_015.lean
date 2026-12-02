import RationalLogCore
/-! Original E2605 617-panel witness: exact rational log cube.
    Chunk 15, nodes 120 through 127.
    Every proposition is proved by norm_num over ℚ, NOT assumed.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem log_receipt_node_120 :
    ValidLogNode (1076516303420175107602866385483883369/100000000000000000000000000000000000:ℚ) 3
      1341875363147226082227990604576576538 1341875363147226082227991579780827692 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_121 :
    ValidLogNode (1098046629488578609754923713193561036/100000000000000000000000000000000000:ℚ) 3
      1375702581141471635102952128265573699 1375702581141471635102953119790951556 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_122 :
    ValidLogNode (1120007562078350181950022187457432256/100000000000000000000000000000000000:ℚ) 3
      1410093573159817237824960828835687875 1410093573159817237824961836817637470 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_123 :
    ValidLogNode (1142407713319917185589022631206580901/100000000000000000000000000000000000:ℚ) 3
      1445052998491718262706802220146554658 1445052998491718262706803244720521027 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_124 :
    ValidLogNode (1165255867586315529300803083830712519/100000000000000000000000000000000000:ℚ) 3
      1480585516426630082061261816057809585 1480585516426630082061262857359237761 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_125 :
    ValidLogNode (1188560984938041839886819145507326769/100000000000000000000000000000000000:ℚ) 3
      1516695786254008068201125130429088247 1516695786254008068201126188593423265 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_126 :
    ValidLogNode (1212332204636802676684555528417473304/100000000000000000000000000000000000:ℚ) 3
      1553388467263307593439177677120026212 1553388467263307593439178752282713110 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_127 :
    ValidLogNode (1236578848729538730218246638985822770/100000000000000000000000000000000000:ℚ) 3
      1590668218743984030088204969990258945 1590668218743984030088206062286742887 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

#print axioms log_receipt_node_120
#print axioms log_receipt_node_121
#print axioms log_receipt_node_122
#print axioms log_receipt_node_123
#print axioms log_receipt_node_124
#print axioms log_receipt_node_125
#print axioms log_receipt_node_126
#print axioms log_receipt_node_127
end GPT6WitnessBridge
