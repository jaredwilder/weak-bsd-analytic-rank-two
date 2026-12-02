import RationalLogCore
/-! Original E2605 617-panel witness: exact rational log cube.
    Chunk 76, nodes 608 through 615.
    Every proposition is proved by norm_num over ℚ, NOT assumed.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem log_receipt_node_608 :
    ValidLogNode (16939649936436400895557217966544811099515/100000000000000000000000000000000000:ℚ) 17
      174533653159382730865811660203194542815 174533653159382730865811802065795768871 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_609 :
    ValidLogNode (17278442935165128913468362325875707321505/100000000000000000000000000000000000:ℚ) 17
      175396256148540781927722684574893552119 175396256148540781927722826904531832185 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_610 :
    ValidLogNode (17624011793868431491737729572393221467935/100000000000000000000000000000000000:ℚ) 17
      176261696644977154728120086886346830189 176261696644977154728120229683789686551 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_611 :
    ValidLogNode (17976492029745800121572484163841085897293/100000000000000000000000000000000000:ℚ) 17
      177129979307981304639316652651414013030 177129979307981304639316795917428967554 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_612 :
    ValidLogNode (18336021870340716124003933847117907615238/100000000000000000000000000000000000:ℚ) 17
      178001108796842687033625167383954736641 178001108796842687033625311119309311191 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_613 :
    ValidLogNode (18702742307747530446484012524060265767542/100000000000000000000000000000000000:ℚ) 17
      178875089770850757283358416597828635721 178875089770850757283358560803290352173 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_614 :
    ValidLogNode (19076797153902481055413692774541471082892/100000000000000000000000000000000000:ℚ) 17
      179751926889294970760829185806895346279 179751926889294970760829330483231726496 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_615 :
    ValidLogNode (19458333096980530676521966630032300504549/100000000000000000000000000000000000:ℚ) 17
      180631624811464782838350260525014503899 180631624811464782838350405672993070188 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

#print axioms log_receipt_node_608
#print axioms log_receipt_node_609
#print axioms log_receipt_node_610
#print axioms log_receipt_node_611
#print axioms log_receipt_node_612
#print axioms log_receipt_node_613
#print axioms log_receipt_node_614
#print axioms log_receipt_node_615
end GPT6WitnessBridge
