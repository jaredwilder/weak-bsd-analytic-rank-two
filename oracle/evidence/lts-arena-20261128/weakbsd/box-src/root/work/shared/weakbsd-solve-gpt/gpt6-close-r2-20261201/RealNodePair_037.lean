import GridOriginalIndex
import LogReceipt_037
import ExpReceipt_037
/-! Exact original E2605 signed heat-kernel endpoint data:
    block 37, nodes 296 through 303.
    True real log-cube + true exp(-C*t) on the ACTUAL gridNode i.
    All numeric data are checked against the original 617 rows.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem real_grid_node_296_value :
    gridNode 296 = (((35127791109008965146439611977026194723/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 296
       (certifiedNodeIntegers.getD 617 0) =
       35127791109008965146439611977026194723 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_296 :
    (20139263042813760812768712328267822020:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 296))^3 ∧
    (Real.log (gridNode 296))^3 ≤
        (20139263042813760812768728151137390049:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((86089906082444637825654535569458256/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 296) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 296) ≤
        (((86089909106592928399794519785080582/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_296_value]
  have hL := validLogNode_sound (35127791109008965146439611977026194723/100000000000000000000000000000000000:ℚ) 8 20139263042813760812768712328267822020 20139263042813760812768728151137390049
    FearlessGridWitness.S log_receipt_node_296
  have hE := exp_actual_node_296
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_297_value :
    gridNode 297 = (((35830346931189144449368404216566718617/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 297
       (certifiedNodeIntegers.getD 617 0) =
       35830346931189144449368404216566718617 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_297 :
    (20344067546662348755620890354813856947:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 297))^3 ∧
    (Real.log (gridNode 297))^3 ≤
        (20344067546662348755620906284775299218:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((85832404448808940760196926957260983/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 297) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 297) ≤
        (((85832407524213825195575479583222904/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_297_value]
  have hL := validLogNode_sound (35830346931189144449368404216566718617/100000000000000000000000000000000000:ℚ) 8 20344067546662348755620890354813856947 20344067546662348755620906284775299218
    FearlessGridWitness.S log_receipt_node_297
  have hE := exp_actual_node_297
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_298_value :
    gridNode 298 = (((36546953869812927338355772300898052989/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 298
       (certifiedNodeIntegers.getD 617 0) =
       36546953869812927338355772300898052989 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_298 :
    (20550255859479182275370365997312224218:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 298))^3 ∧
    (Real.log (gridNode 298))^3 ≤
        (20550255859479182275370382034726727602:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((85570546234433094012602335078001305/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 298) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 298) ≤
        (((85570549361775957004550244049164063/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_298_value]
  have hL := validLogNode_sound (36546953869812927338355772300898052989/100000000000000000000000000000000000:ℚ) 8 20550255859479182275370365997312224218 20550255859479182275370382034726727602
    FearlessGridWitness.S log_receipt_node_298
  have hE := exp_actual_node_298
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_299_value :
    gridNode 299 = (((37277892947209185885122887746916014048/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 299
       (certifiedNodeIntegers.getD 617 0) =
       37277892947209185885122887746916014048 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_299 :
    (20757832640553716744329924769622559411:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 299))^3 ∧
    (Real.log (gridNode 299))^3 ≤
        (20757832640553716744329940914851310557:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((85304273844392202196800398319009186/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 299) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 299) ≤
        (((85304277024355849778641345157434471/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_299_value]
  have hL := validLogNode_sound (37277892947209185885122887746916014048/100000000000000000000000000000000000:ℚ) 8 20757832640553716744329924769622559411 20757832640553716744329940914851310557
    FearlessGridWitness.S log_receipt_node_299
  have hE := exp_actual_node_299
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_300_value :
    gridNode 300 = (((38023450806153369602825345501854334328/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 300
       (certifiedNodeIntegers.getD 617 0) =
       38023450806153369602825345501854334328 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_300 :
    (20966802549175407534812352185604498200:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 300))^3 ∧
    (Real.log (gridNode 300))^3 ≤
        (20966802549175407534812368439008683761:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((85033529579213907679505695544742572/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 300) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 300) ≤
        (((85033532812482197978341653092245035/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_300_value]
  have hL := validLogNode_sound (38023450806153369602825345501854334328/100000000000000000000000000000000000:ℚ) 8 20966802549175407534812352185604498200 20966802549175407534812368439008683761
    FearlessGridWitness.S log_receipt_node_300
  have hE := exp_actual_node_300
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_301_value :
    gridNode 301 = (((38783919822276436994881852411891421014/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 301
       (certifiedNodeIntegers.getD 617 0) =
       38783919822276436994881852411891421014 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_301 :
    (21177170244633710019130433759117675838:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 301))^3 ∧
    (Real.log (gridNode 301))^3 ≤
        (21177170244633710019130450121058482899:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((84758255666819544834643274542901730/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 301) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 301) ≤
        (((84758258954077000638944353131774404/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_301_value]
  have hL := validLogNode_sound (38783919822276436994881852411891421014/100000000000000000000000000000000000:ℚ) 8 21177170244633710019130433759117675838 21177170244633710019130450121058482899
    FearlessGridWitness.S log_receipt_node_301
  have hE := exp_actual_node_301
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_302_value :
    gridNode 302 = (((39559598218721965734779489460129249434/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 302
       (certifiedNodeIntegers.getD 617 0) =
       39559598218721965734779489460129249434 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_302 :
    (21388940386218079569596955004021727577:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 302))^3 ∧
    (Real.log (gridNode 302))^3 ≤
        (21388940386218079569596971474860343325:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((84478394296023052313967633512628139/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 302) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 302) ≤
        (((84478397637954454930144389510137470/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_302_value]
  have hL := validLogNode_sound (39559598218721965734779489460129249434/100000000000000000000000000000000000:ℚ) 8 21388940386218079569596955004021727577 21388940386218079569596971474860343325
    FearlessGridWitness.S log_receipt_node_302
  have hE := exp_actual_node_302
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_303_value :
    gridNode 303 = (((40350790183096405049475079249331834422/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 303
       (certifiedNodeIntegers.getD 617 0) =
       40350790183096405049475079249331834422 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_303 :
    (21602117633217971558524701434176284765:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 303))^3 ∧
    (Real.log (gridNode 303))^3 ≤
        (21602117633217971558524718014273900723:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((84193887651631931401943928298158833/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 303) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 303) ≤
        (((84193891048921895273802106460120860/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_303_value]
  have hL := validLogNode_sound (40350790183096405049475079249331834422/100000000000000000000000000000000000:ℚ) 8 21602117633217971558524701434176284765 21602117633217971558524718014273900723
    FearlessGridWitness.S log_receipt_node_303
  have hE := exp_actual_node_303
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

#print axioms real_node_pair_296
#print axioms real_node_pair_297
#print axioms real_node_pair_298
#print axioms real_node_pair_299
#print axioms real_node_pair_300
#print axioms real_node_pair_301
#print axioms real_node_pair_302
#print axioms real_node_pair_303
end GPT6WitnessBridge
