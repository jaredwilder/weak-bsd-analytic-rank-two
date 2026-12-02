import GridOriginalIndex
import LogReceipt_001
import ExpReceipt_001
/-! Exact original E2605 signed heat-kernel endpoint data:
    block 1, nodes 8 through 15.
    True real log-cube + true exp(-C*t) on the ACTUAL gridNode i.
    All numeric data are checked against the original 617 rows.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem real_grid_node_008_value :
    gridNode 8 = (((117165938100226560000000000000000000/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 8
       (certifiedNodeIntegers.getD 617 0) =
       117165938100226560000000000000000000 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_008 :
    (397592700191770691030516022235528:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 8))^3 ∧
    (Real.log (gridNode 8))^3 ≤
        (397592700191770691030516022235529:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99950055217007624821353907431402362/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 8) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 8) ≤
        (((99950055228718366804710099588110525/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_008_value]
  have hL := validLogNode_sound (117165938100226560000000000000000000/100000000000000000000000000000000000:ℚ) 0 397592700191770691030516022235528 397592700191770691030516022235529
    FearlessGridWitness.S log_receipt_node_008
  have hE := exp_actual_node_008
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_009_value :
    gridNode 9 = (((119509256862231091200000000000000000/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 9
       (certifiedNodeIntegers.getD 617 0) =
       119509256862231091200000000000000000 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_009 :
    (566103668827736003439933945722070:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 9))^3 ∧
    (Real.log (gridNode 9))^3 ≤
        (566103668827736003439933945722072:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99949056575826397260634091538307846/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 9) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 9) ≤
        (((99949056587771234736805955300916493/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_009_value]
  have hL := validLogNode_sound (119509256862231091200000000000000000/100000000000000000000000000000000000:ℚ) 0 566103668827736003439933945722070 566103668827736003439933945722072
    FearlessGridWitness.S log_receipt_node_009
  have hE := exp_actual_node_009
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_010_value :
    gridNode 10 = (((121899441999475713024000000000000000/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 10
       (certifiedNodeIntegers.getD 617 0) =
       121899441999475713024000000000000000 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_010 :
    (776548242562052130918976605928766:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 10))^3 ∧
    (Real.log (gridNode 10))^3 ≤
        (776548242562052130918976605928767:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99948037972100700285585421957258497/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 10) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 10) ≤
        (((99948037984284310344069495069114192/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_010_value]
  have hL := validLogNode_sound (121899441999475713024000000000000000/100000000000000000000000000000000000:ℚ) 0 776548242562052130918976605928766 776548242562052130918976605928767
    FearlessGridWitness.S log_receipt_node_010
  have hE := exp_actual_node_010
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_011_value :
    gridNode 11 = (((124337430839465227284480000000000000/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 11
       (certifiedNodeIntegers.getD 617 0) =
       124337430839465227284480000000000000 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_011 :
    (1033585710850091386253157862491188:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 11))^3 ∧
    (Real.log (gridNode 11))^3 ≤
        (1033585710850091386253157862491189:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99946999006994813371792288673543687/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 11) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 11) ≤
        (((99946999019421966449209186172461949/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_011_value]
  have hL := validLogNode_sound (124337430839465227284480000000000000/100000000000000000000000000000000000:ℚ) 0 1033585710850091386253157862491188 1033585710850091386253157862491189
    FearlessGridWitness.S log_receipt_node_011
  have hE := exp_actual_node_011
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_012_value :
    gridNode 12 = (((126824179456254531830169600000000000/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 12
       (certifiedNodeIntegers.getD 617 0) =
       126824179456254531830169600000000000 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_012 :
    (1341875363147226082227991575044908:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 12))^3 ∧
    (Real.log (gridNode 12))^3 ≤
        (1341875363147226082227991575044909:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99945939273713067735746081861749582/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 12) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 12) ≤
        (((99945939286388629474923169548903610/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_012_value]
  have hL := validLogNode_sound (126824179456254531830169600000000000/100000000000000000000000000000000000:ℚ) 0 1341875363147226082227991575044908 1341875363147226082227991575044909
    FearlessGridWitness.S log_receipt_node_012
  have hE := exp_actual_node_012
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_013_value :
    gridNode 13 = (((129360663045379622466772992000000000/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 13
       (certifiedNodeIntegers.getD 617 0) =
       129360663045379622466772992000000000 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_013 :
    (1706076488908828531628991603225500:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 13))^3 ∧
    (Real.log (gridNode 13))^3 ≤
        (1706076488908828531628991603225501:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99944858357341324313977341202957048/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 13) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 13) ≤
        (((99944858370270257459895813455357099/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_013_value]
  have hL := validLogNode_sound (129360663045379622466772992000000000/100000000000000000000000000000000000:ℚ) 0 1706076488908828531628991603225500 1706076488908828531628991603225501
    FearlessGridWitness.S log_receipt_node_013
  have hE := exp_actual_node_013
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_014_value :
    gridNode 14 = (((131947876306287214916108451840000000/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 14
       (certifiedNodeIntegers.getD 617 0) =
       131947876306287214916108451840000000 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_014 :
    (2130848377590271047241671806668535:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 14))^3 ∧
    (Real.log (gridNode 14))^3 ≤
        (2130848377590271047241671806668536:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99943755834685308625343673759333372/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 14) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 14) ≤
        (((99943755847872674958674524474572162/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_014_value]
  have hL := validLogNode_sound (131947876306287214916108451840000000/100000000000000000000000000000000000:ℚ) 0 2130848377590271047241671806668535 2130848377590271047241671806668536
    FearlessGridWitness.S log_receipt_node_014
  have hE := exp_actual_node_014
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_015_value :
    gridNode 15 = (((134586833832412959214430620876800000/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 15
       (certifiedNodeIntegers.getD 617 0) =
       134586833832412959214430620876800000 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_015 :
    (2620850318646925941851546045009587:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 15))^3 ∧
    (Real.log (gridNode 15))^3 ≤
        (2620850318646925941851546045009588:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99942631274105740756480774724635141/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 15) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 15) ≤
        (((99942631287556703065448123945285189/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_015_value]
  have hL := validLogNode_sound (134586833832412959214430620876800000/100000000000000000000000000000000000:ℚ) 0 2620850318646925941851546045009587 2620850318646925941851546045009588
    FearlessGridWitness.S log_receipt_node_015
  have hE := exp_actual_node_015
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

#print axioms real_node_pair_008
#print axioms real_node_pair_009
#print axioms real_node_pair_010
#print axioms real_node_pair_011
#print axioms real_node_pair_012
#print axioms real_node_pair_013
#print axioms real_node_pair_014
#print axioms real_node_pair_015
end GPT6WitnessBridge
