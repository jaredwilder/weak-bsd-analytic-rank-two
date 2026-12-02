import RationalLogCore
/-! Original E2605 617-panel witness: exact rational log cube.
    Chunk 32, nodes 256 through 263.
    Every proposition is proved by norm_num over ℚ, NOT assumed.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem log_receipt_node_256 :
    ValidLogNode (15909039899899323954614938619487569460/100000000000000000000000000000000000:ℚ) 7
      13028317599883942003687938710958977244 13028317599883942003687949066905750841 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_257 :
    ValidLogNode (16227220697897310433707237391877320849/100000000000000000000000000000000000:ℚ) 7
      13181590362356112167132333475837199365 13181590362356112167132343912847826266 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_258 :
    ValidLogNode (16551765111855256642381382139714867265/100000000000000000000000000000000000:ℚ) 7
      13336060562218313014962605302327259939 13336060562218313014962615820717778630 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_259 :
    ValidLogNode (16882800414092361775229009782509164610/100000000000000000000000000000000000:ℚ) 7
      13491732858759999919491539704288794621 13491732858759999919491550304375243594 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_260 :
    ValidLogNode (17220456422374209010733589978159347902/100000000000000000000000000000000000:ℚ) 7
      13648611911270628253031922195581438983 13648611911270628253031932877679856575 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_261 :
    ValidLogNode (17564865550821693190948261777722534860/100000000000000000000000000000000000:ℚ) 7
      13806702379039653387896538290064828670 13806702379039653387896549054491253219 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_262 :
    ValidLogNode (17916162861838127054767227013276985557/100000000000000000000000000000000000:ℚ) 7
      13966008921356530696398173501598599100 13966008921356530696398184348669069176 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_263 :
    ValidLogNode (18274486119074889595862571553542525268/100000000000000000000000000000000000:ℚ) 7
      14126536197510715550849613344042385922 14126536197510715550849624274072939868 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

#print axioms log_receipt_node_256
#print axioms log_receipt_node_257
#print axioms log_receipt_node_258
#print axioms log_receipt_node_259
#print axioms log_receipt_node_260
#print axioms log_receipt_node_261
#print axioms log_receipt_node_262
#print axioms log_receipt_node_263
end GPT6WitnessBridge
