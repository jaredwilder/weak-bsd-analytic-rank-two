import GridOriginalIndex
import LogReceipt_070
import ExpReceipt_070
/-! Exact original E2605 signed heat-kernel endpoint data:
    block 70, nodes 560 through 567.
    True real log-cube + true exp(-C*t) on the ACTUAL gridNode i.
    All numeric data are checked against the original 617 rows.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem real_grid_node_560_value :
    gridNode 560 = (((6547811776356535886047612870854428494106/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 560
       (certifiedNodeIntegers.getD 617 0) =
       6547811776356535886047612870854428494106 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_560 :
    (136374296165777347023466883306017320748:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 560))^3 ∧
    (Real.log (gridNode 560))^3 ≤
        (136374296165777347023466996174829981352:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((75008786397448624379007/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 560) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 560) ≤
        (((75009277542471488632583/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_560_value]
  have hL := validLogNode_sound (6547811776356535886047612870854428494106/100000000000000000000000000000000000:ℚ) 15 136374296165777347023466883306017320748 136374296165777347023466996174829981352
    FearlessGridWitness.S log_receipt_node_560
  have hE := exp_actual_node_560
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_561_value :
    gridNode 561 = (((6678768011883666603768565128271517063988/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 561
       (certifiedNodeIntegers.getD 617 0) =
       6678768011883666603768565128271517063988 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_561 :
    (137106178129975472477867530496294958570:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 561))^3 ∧
    (Real.log (gridNode 561))^3 ≤
        (137106178129975472477867644169353151515:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((42915520244739681106018/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 561) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 561) ≤
        (((42915806868500650756982/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_561_value]
  have hL := validLogNode_sound (6678768011883666603768565128271517063988/100000000000000000000000000000000000:ℚ) 16 137106178129975472477867530496294958570 137106178129975472477867644169353151515
    FearlessGridWitness.S log_receipt_node_561
  have hE := exp_actual_node_561
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_562_value :
    gridNode 562 = (((6812343372121339935843936430836947405267/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 562
       (certifiedNodeIntegers.getD 617 0) =
       6812343372121339935843936430836947405267 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_562 :
    (137840673955558061799740851358439925021:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 562))^3 ∧
    (Real.log (gridNode 562))^3 ≤
        (137840673955558061799740965437110849097:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((24281005608609622878288/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 562) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 562) ≤
        (((24281171019720667134433/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_562_value]
  have hL := validLogNode_sound (6812343372121339935843936430836947405267/100000000000000000000000000000000000:ℚ) 16 137840673955558061799740851358439925021 137840673955558061799740965437110849097
    FearlessGridWitness.S log_receipt_node_562
  have hE := exp_actual_node_562
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_563_value :
    gridNode 563 = (((6948590239563766734560815159453686353372/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 563
       (certifiedNodeIntegers.getD 617 0) =
       6948590239563766734560815159453686353372 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_563 :
    (138577788301814570361399631008981217836:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 563))^3 ∧
    (Real.log (gridNode 563))^3 ≤
        (138577788301814570361399745493987246921:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((13582258840237452646105/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 563) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 563) ≤
        (((13582353218116557373808/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_563_value]
  have hL := validLogNode_sound (6948590239563766734560815159453686353372/100000000000000000000000000000000000:ℚ) 16 138577788301814570361399631008981217836 138577788301814570361399745493987246921
    FearlessGridWitness.S log_receipt_node_563
  have hE := exp_actual_node_563
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_564_value :
    gridNode 564 = (((7087562044355042069252031462642760080439/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 564
       (certifiedNodeIntegers.getD 617 0) =
       7087562044355042069252031462642760080439 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_564 :
    (139317525828034453535156654961778472982:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 564))^3 ∧
    (Real.log (gridNode 564))^3 ≤
        (139317525828034453535156769853841979845:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((7509853114633599477352/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 564) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 564) ≤
        (((7509906341372117118965/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_564_value]
  have hL := validLogNode_sound (7087562044355042069252031462642760080439/100000000000000000000000000000000000:ℚ) 16 139317525828034453535156654961778472982 139317525828034453535156769853841979845
    FearlessGridWitness.S log_receipt_node_564
  have hE := exp_actual_node_564
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_565_value :
    gridNode 565 = (((7229313285242142910637072091895615282047/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 565
       (certifiedNodeIntegers.getD 617 0) =
       7229313285242142910637072091895615282047 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_565 :
    (140059891193507166693324708730691325257:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 565))^3 ∧
    (Real.log (gridNode 565))^3 ≤
        (140059891193507166693324824030534683809:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((4103402054565021390885/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 565) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 565) ≤
        (((4103431719451237396515/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_565_value]
  have hL := validLogNode_sound (7229313285242142910637072091895615282047/100000000000000000000000000000000000:ℚ) 16 140059891193507166693324708730691325257 140059891193507166693324824030534683809
    FearlessGridWitness.S log_receipt_node_565
  have hE := exp_actual_node_565
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_566_value :
    gridNode 566 = (((7373899550946985768849813533733527587687/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 566
       (certifiedNodeIntegers.getD 617 0) =
       7373899550946985768849813533733527587687 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_566 :
    (140804889057522165208216577829579410626:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 566))^3 ∧
    (Real.log (gridNode 566))^3 ≤
        (140804889057522165208216693537924994748:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((2215169448429384714736/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 566) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 566) ≤
        (((2215185782926610156522/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_566_value]
  have hL := validLogNode_sound (7373899550946985768849813533733527587687/100000000000000000000000000000000000:ℚ) 16 140804889057522165208216577829579410626 140804889057522165208216693537924994748
    FearlessGridWitness.S log_receipt_node_566
  have hE := exp_actual_node_566
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_567_value :
    gridNode 567 = (((7521377541965925484226809804408198139440/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 567
       (certifiedNodeIntegers.getD 617 0) =
       7521377541965925484226809804408198139440 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_567 :
    (141552524079368904452145047772302365024:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 567))^3 ∧
    (Real.log (gridNode 567))^3 ≤
        (141552524079368904452145163889872547490:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((1181177300016368451588/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 567) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 567) ≤
        (((1181186184130196219881/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_567_value]
  have hL := validLogNode_sound (7521377541965925484226809804408198139440/100000000000000000000000000000000000:ℚ) 16 141552524079368904452145047772302365024 141552524079368904452145163889872547490
    FearlessGridWitness.S log_receipt_node_567
  have hE := exp_actual_node_567
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

#print axioms real_node_pair_560
#print axioms real_node_pair_561
#print axioms real_node_pair_562
#print axioms real_node_pair_563
#print axioms real_node_pair_564
#print axioms real_node_pair_565
#print axioms real_node_pair_566
#print axioms real_node_pair_567
end GPT6WitnessBridge
