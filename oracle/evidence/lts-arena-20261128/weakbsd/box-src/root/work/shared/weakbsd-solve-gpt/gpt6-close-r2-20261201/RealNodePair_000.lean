import GridOriginalIndex
import LogReceipt_000
import ExpReceipt_000
/-! Exact original E2605 signed heat-kernel endpoint data:
    block 0, nodes 0 through 7.
    True real log-cube + true exp(-C*t) on the ACTUAL gridNode i.
    All numeric data are checked against the original 617 rows.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem real_grid_node_000_value :
    gridNode 0 = (((100000000000000000000000000000000000/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 0
       (certifiedNodeIntegers.getD 617 0) =
       100000000000000000000000000000000000 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_000 :
    (0:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 0))^3 ∧
    (Real.log (gridNode 0))^3 ≤
        (0:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99957371048720478553493042014910196/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 0) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 0) ≤
        (((99957371058716215658864876725519763/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_000_value]
  have hL := validLogNode_sound (100000000000000000000000000000000000/100000000000000000000000000000000000:ℚ) 0 0 0
    FearlessGridWitness.S log_receipt_node_000
  have hE := exp_actual_node_000
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_001_value :
    gridNode 1 = (((102000000000000000000000000000000000/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 1
       (certifiedNodeIntegers.getD 617 0) =
       102000000000000000000000000000000000 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_001 :
    (776548242562052130918976605928:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 1))^3 ∧
    (Real.log (gridNode 1))^3 ≤
        (776548242562052130918976605929:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99956518655077909104625001284671179/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 1) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 1) ≤
        (((99956518665273474007962921823404324/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_001_value]
  have hL := validLogNode_sound (102000000000000000000000000000000000/100000000000000000000000000000000000:ℚ) 0 776548242562052130918976605928 776548242562052130918976605929
    FearlessGridWitness.S log_receipt_node_001
  have hE := exp_actual_node_001
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_002_value :
    gridNode 2 = (((104040000000000000000000000000000000/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 2
       (certifiedNodeIntegers.getD 617 0) =
       104040000000000000000000000000000000 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_002 :
    (6212385940496417047351812847430:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 2))^3 ∧
    (Real.log (gridNode 2))^3 ≤
        (6212385940496417047351812847431:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99955649221050854898745881818977491/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 2) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 2) ≤
        (((99955649231450240644244988809114496/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_002_value]
  have hL := validLogNode_sound (104040000000000000000000000000000000/100000000000000000000000000000000000:ℚ) 0 6212385940496417047351812847430 6212385940496417047351812847431
    FearlessGridWitness.S log_receipt_node_002
  have hE := exp_actual_node_002
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_003_value :
    gridNode 3 = (((106120800000000000000000000000000000/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 3
       (certifiedNodeIntegers.getD 617 0) =
       106120800000000000000000000000000000 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_003 :
    (20966802549175407534812368360076:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 3))^3 ∧
    (Real.log (gridNode 3))^3 ≤
        (20966802549175407534812368360077:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99954762406134088477618483316161382/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 3) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 3) ≤
        (((99954762416741367828530184177938199/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_003_value]
  have hL := validLogNode_sound (106120800000000000000000000000000000/100000000000000000000000000000000000:ℚ) 0 20966802549175407534812368360076 20966802549175407534812368360077
    FearlessGridWitness.S log_receipt_node_003
  have hE := exp_actual_node_003
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_004_value :
    gridNode 4 = (((108243216000000000000000000000000000/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 4
       (certifiedNodeIntegers.getD 617 0) =
       108243216000000000000000000000000000 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_004 :
    (49699087523971336378814502779441:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 4))^3 ∧
    (Real.log (gridNode 4))^3 ≤
        (49699087523971336378814502779442:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99953857863024493160469782584626929/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 4) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 4) ≤
        (((99953857873843820187756000587270210/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_004_value]
  have hL := validLogNode_sound (108243216000000000000000000000000000/100000000000000000000000000000000000:ℚ) 0 49699087523971336378814502779441 49699087523971336378814502779442
    FearlessGridWitness.S log_receipt_node_004
  have hE := exp_actual_node_004
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_005_value :
    gridNode 5 = (((110408080320000000000000000000000000/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 5
       (certifiedNodeIntegers.getD 617 0) =
       110408080320000000000000000000000000 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_005 :
    (97068530320256516364872075741095:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 5))^3 ∧
    (Real.log (gridNode 5))^3 ≤
        (97068530320256516364872075741096:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99952935237485598504913124823725632/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 5) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 5) ≤
        (((99952935248521210207442403409904735/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_005_value]
  have hL := validLogNode_sound (110408080320000000000000000000000000/100000000000000000000000000000000000:ℚ) 0 97068530320256516364872075741095 97068530320256516364872075741096
    FearlessGridWitness.S log_receipt_node_005
  have hE := exp_actual_node_005
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_006_value :
    gridNode 6 = (((112616241926400000000000000000000000/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 6
       (certifiedNodeIntegers.getD 617 0) =
       112616241926400000000000000000000000 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_006 :
    (167734420393403260278498946880613:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 6))^3 ∧
    (Real.log (gridNode 6))^3 ≤
        (167734420393403260278498946880614:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99951994168209426388670225297663257/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 6) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 6) ≤
        (((99951994179465644345577236478044484/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_006_value]
  have hL := validLogNode_sound (112616241926400000000000000000000000/100000000000000000000000000000000000:ℚ) 0 167734420393403260278498946880613 167734420393403260278498946880614
    FearlessGridWitness.S log_receipt_node_006
  have hE := exp_actual_node_006
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_007_value :
    gridNode 7 = (((114868566764928000000000000000000000/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 7
       (certifiedNodeIntegers.getD 617 0) =
       114868566764928000000000000000000000 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_007 :
    (266356047198783880905208975833566:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 7))^3 ∧
    (Real.log (gridNode 7))^3 ≤
        (266356047198783880905208975833568:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99951034286675594727986554424960366/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 7) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 7) ≤
        (((99951034298156826783828573988861968/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_007_value]
  have hL := validLogNode_sound (114868566764928000000000000000000000/100000000000000000000000000000000000:ℚ) 0 266356047198783880905208975833566 266356047198783880905208975833568
    FearlessGridWitness.S log_receipt_node_007
  have hE := exp_actual_node_007
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

#print axioms real_node_pair_000
#print axioms real_node_pair_001
#print axioms real_node_pair_002
#print axioms real_node_pair_003
#print axioms real_node_pair_004
#print axioms real_node_pair_005
#print axioms real_node_pair_006
#print axioms real_node_pair_007
end GPT6WitnessBridge
