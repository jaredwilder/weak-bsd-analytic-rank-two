import GridOriginalIndex
import LogReceipt_076
import ExpReceipt_076
/-! Exact original E2605 signed heat-kernel endpoint data:
    block 76, nodes 608 through 615.
    True real log-cube + true exp(-C*t) on the ACTUAL gridNode i.
    All numeric data are checked against the original 617 rows.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem real_grid_node_608_value :
    gridNode 608 = (((16939649936436400895557217966544811099515/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 608
       (certifiedNodeIntegers.getD 617 0) =
       16939649936436400895557217966544811099515 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_608 :
    (174533653159382730865811660203194542815:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 608))^3 ∧
    (Real.log (gridNode 608))^3 ≤
        (174533653159382730865811802065795768871:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((4286/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 608) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 608) ≤
        (((4287/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_608_value]
  have hL := validLogNode_sound (16939649936436400895557217966544811099515/100000000000000000000000000000000000:ℚ) 17 174533653159382730865811660203194542815 174533653159382730865811802065795768871
    FearlessGridWitness.S log_receipt_node_608
  have hE := exp_actual_node_608
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_609_value :
    gridNode 609 = (((17278442935165128913468362325875707321505/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 609
       (certifiedNodeIntegers.getD 617 0) =
       17278442935165128913468362325875707321505 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_609 :
    (175396256148540781927722684574893552119:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 609))^3 ∧
    (Real.log (gridNode 609))^3 ≤
        (175396256148540781927722826904531832185:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((1010/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 609) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 609) ≤
        (((1011/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_609_value]
  have hL := validLogNode_sound (17278442935165128913468362325875707321505/100000000000000000000000000000000000:ℚ) 17 175396256148540781927722684574893552119 175396256148540781927722826904531832185
    FearlessGridWitness.S log_receipt_node_609
  have hE := exp_actual_node_609
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_610_value :
    gridNode 610 = (((17624011793868431491737729572393221467935/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 610
       (certifiedNodeIntegers.getD 617 0) =
       17624011793868431491737729572393221467935 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_610 :
    (176261696644977154728120086886346830189:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 610))^3 ∧
    (Real.log (gridNode 610))^3 ≤
        (176261696644977154728120229683789686551:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((231/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 610) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 610) ≤
        (((232/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_610_value]
  have hL := validLogNode_sound (17624011793868431491737729572393221467935/100000000000000000000000000000000000:ℚ) 17 176261696644977154728120086886346830189 176261696644977154728120229683789686551
    FearlessGridWitness.S log_receipt_node_610
  have hE := exp_actual_node_610
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_611_value :
    gridNode 611 = (((17976492029745800121572484163841085897293/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 611
       (certifiedNodeIntegers.getD 617 0) =
       17976492029745800121572484163841085897293 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_611 :
    (177129979307981304639316652651414013030:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 611))^3 ∧
    (Real.log (gridNode 611))^3 ≤
        (177129979307981304639316795917428967554:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((51/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 611) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 611) ≤
        (((52/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_611_value]
  have hL := validLogNode_sound (17976492029745800121572484163841085897293/100000000000000000000000000000000000:ℚ) 17 177129979307981304639316652651414013030 177129979307981304639316795917428967554
    FearlessGridWitness.S log_receipt_node_611
  have hE := exp_actual_node_611
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_612_value :
    gridNode 612 = (((18336021870340716124003933847117907615238/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 612
       (certifiedNodeIntegers.getD 617 0) =
       18336021870340716124003933847117907615238 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_612 :
    (178001108796842687033625167383954736641:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 612))^3 ∧
    (Real.log (gridNode 612))^3 ≤
        (178001108796842687033625311119309311191:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((11/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 612) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 612) ≤
        (((12/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_612_value]
  have hL := validLogNode_sound (18336021870340716124003933847117907615238/100000000000000000000000000000000000:ℚ) 17 178001108796842687033625167383954736641 178001108796842687033625311119309311191
    FearlessGridWitness.S log_receipt_node_612
  have hE := exp_actual_node_612
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_613_value :
    gridNode 613 = (((18702742307747530446484012524060265767542/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 613
       (certifiedNodeIntegers.getD 617 0) =
       18702742307747530446484012524060265767542 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_613 :
    (178875089770850757283358416597828635721:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 613))^3 ∧
    (Real.log (gridNode 613))^3 ≤
        (178875089770850757283358560803290352173:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((2/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 613) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 613) ≤
        (((3/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_613_value]
  have hL := validLogNode_sound (18702742307747530446484012524060265767542/100000000000000000000000000000000000:ℚ) 17 178875089770850757283358416597828635721 178875089770850757283358560803290352173
    FearlessGridWitness.S log_receipt_node_613
  have hE := exp_actual_node_613
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_614_value :
    gridNode 614 = (((19076797153902481055413692774541471082892/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 614
       (certifiedNodeIntegers.getD 617 0) =
       19076797153902481055413692774541471082892 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_614 :
    (179751926889294970760829185806895346279:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 614))^3 ∧
    (Real.log (gridNode 614))^3 ≤
        (179751926889294970760829330483231726496:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((0/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 614) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 614) ≤
        (((1/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_614_value]
  have hL := validLogNode_sound (19076797153902481055413692774541471082892/100000000000000000000000000000000000:ℚ) 17 179751926889294970760829185806895346279 179751926889294970760829330483231726496
    FearlessGridWitness.S log_receipt_node_614
  have hE := exp_actual_node_614
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_615_value :
    gridNode 615 = (((19458333096980530676521966630032300504549/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 615
       (certifiedNodeIntegers.getD 617 0) =
       19458333096980530676521966630032300504549 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_615 :
    (180631624811464782838350260525014503899:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 615))^3 ∧
    (Real.log (gridNode 615))^3 ≤
        (180631624811464782838350405672993070188:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((0/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 615) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 615) ≤
        (((1/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_615_value]
  have hL := validLogNode_sound (19458333096980530676521966630032300504549/100000000000000000000000000000000000:ℚ) 17 180631624811464782838350260525014503899 180631624811464782838350405672993070188
    FearlessGridWitness.S log_receipt_node_615
  have hE := exp_actual_node_615
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

#print axioms real_node_pair_608
#print axioms real_node_pair_609
#print axioms real_node_pair_610
#print axioms real_node_pair_611
#print axioms real_node_pair_612
#print axioms real_node_pair_613
#print axioms real_node_pair_614
#print axioms real_node_pair_615
end GPT6WitnessBridge
