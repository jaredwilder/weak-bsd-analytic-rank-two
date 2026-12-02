import RationalLogCore
/-! Original E2605 617-panel witness: exact rational log cube.
    Chunk 19, nodes 152 through 159.
    Every proposition is proved by norm_num over ℚ, NOT assumed.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem log_receipt_node_152 :
    ValidLogNode (2028738671853975704916501682548203014/100000000000000000000000000000000000:ℚ) 4
      2727088330615355169778307320430124720 2727088330615355169778309406644848657 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_153 :
    ValidLogNode (2069313445291055219014831716199167074/100000000000000000000000000000000000:ℚ) 4
      2781267324950666984900393371842424264 2781267324950666984900395485597638629 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_154 :
    ValidLogNode (2110699714196876323395128350523150415/100000000000000000000000000000000000:ℚ) 4
      2836159190572650763878663043599250088 2836159190572650763878665185075548231 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_155 :
    ValidLogNode (2152913708480813849863030917533613423/100000000000000000000000000000000000:ℚ) 4
      2891768586770761879025901849560237706 2891768586770761879025904018938213063 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_156 :
    ValidLogNode (2195971982650430126860291535884285691/100000000000000000000000000000000000:ℚ) 4
      2948100172834455702654895303585022721 2948100172834455702654897501045268641 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_157 :
    ValidLogNode (2239891422303438729397497366601971404/100000000000000000000000000000000000:ℚ) 4
      3005158608053187607078428919533240702 3005158608053187607078431145256350565 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_158 :
    ValidLogNode (2284689250749507503985447313934010832/100000000000000000000000000000000000:ℚ) 4
      3062948551716412964609288211264527250 3062948551716412964609290465431094442 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_159 :
    ValidLogNode (2330383035764497654065156260212691048/100000000000000000000000000000000000:ℚ) 4
      3121474663113587147560258692638517885 3121474663113587147560260975429135780 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

#print axioms log_receipt_node_152
#print axioms log_receipt_node_153
#print axioms log_receipt_node_154
#print axioms log_receipt_node_155
#print axioms log_receipt_node_156
#print axioms log_receipt_node_157
#print axioms log_receipt_node_158
#print axioms log_receipt_node_159
end GPT6WitnessBridge
