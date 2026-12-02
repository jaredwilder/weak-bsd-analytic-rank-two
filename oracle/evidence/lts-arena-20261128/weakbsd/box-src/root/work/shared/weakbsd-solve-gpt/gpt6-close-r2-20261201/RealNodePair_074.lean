import GridOriginalIndex
import LogReceipt_074
import ExpReceipt_074
/-! Exact original E2605 signed heat-kernel endpoint data:
    block 74, nodes 592 through 599.
    True real log-cube + true exp(-C*t) on the ACTUAL gridNode i.
    All numeric data are checked against the original 617 rows.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem real_grid_node_592_value :
    gridNode 592 = (((12339617081981693014637846495978322410649/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 592
       (certifiedNodeIntegers.getD 617 0) =
       12339617081981693014637846495978322410649 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_592 :
    (161114104342510086502149698504614140468:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 592))^3 ∧
    (Real.log (gridNode 592))^3 ≤
        (161114104342510086502149825209590533574:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((1413047142053/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 592) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 592) ≤
        (((1413064578622/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_592_value]
  have hL := validLogNode_sound (12339617081981693014637846495978322410649/100000000000000000000000000000000000:ℚ) 16 161114104342510086502149698504614140468 161114104342510086502149825209590533574
    FearlessGridWitness.S log_receipt_node_592
  have hE := exp_actual_node_592
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_593_value :
    gridNode 593 = (((12586409423621326874930603425897888858861/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 593
       (certifiedNodeIntegers.getD 617 0) =
       12586409423621326874930603425897888858861 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_593 :
    (161931940878580920382817505370520723771:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 593))^3 ∧
    (Real.log (gridNode 593))^3 ≤
        (161931940878580920382817632886433359961:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((493355284037/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 593) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 593) ≤
        (((493361493649/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_593_value]
  have hL := validLogNode_sound (12586409423621326874930603425897888858861/100000000000000000000000000000000000:ℚ) 16 161931940878580920382817505370520723771 161931940878580920382817632886433359961
    FearlessGridWitness.S log_receipt_node_593
  have hE := exp_actual_node_593
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_594_value :
    gridNode 594 = (((12838137612093753412429215494415846636038/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 594
       (certifiedNodeIntegers.getD 617 0) =
       12838137612093753412429215494415846636038 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_594 :
    (162752540373298790044967120855372521089:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 594))^3 ∧
    (Real.log (gridNode 594))^3 ≤
        (162752540373298790044967250287290822908:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((168664226791/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 594) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 594) ≤
        (((168666392140/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_594_value]
  have hL := validLogNode_sound (12838137612093753412429215494415846636038/100000000000000000000000000000000000:ℚ) 16 162752540373298790044967120855372521089 162752540373298790044967250287290822908
    FearlessGridWitness.S log_receipt_node_594
  have hE := exp_actual_node_594
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_595_value :
    gridNode 595 = (((13094900364335628480677799804304163568758/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 595
       (certifiedNodeIntegers.getD 617 0) =
       13094900364335628480677799804304163568758 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_595 :
    (163575907485953150860911327558360952576:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 595))^3 ∧
    (Real.log (gridNode 595))^3 ≤
        (163575907485953150860911462941151834721:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((56436937524/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 595) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 595) ≤
        (((56437676566/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_595_value]
  have hL := validLogNode_sound (13094900364335628480677799804304163568758/100000000000000000000000000000000000:ℚ) 16 163575907485953150860911327558360952576 163575907485953150860911462941151834721
    FearlessGridWitness.S log_receipt_node_595
  have hE := exp_actual_node_595
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_596_value :
    gridNode 596 = (((13356798371622341050291355800390246840133/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 596
       (certifiedNodeIntegers.getD 617 0) =
       13356798371622341050291355800390246840133 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_596 :
    (164402046875833458202962919998732083583:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 596))^3 ∧
    (Real.log (gridNode 596))^3 ≤
        (164402046875833458202963056316755361370:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((18475436512/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 596) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 596) ≤
        (((18475683287/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_596_value]
  have hL := validLogNode_sound (13356798371622341050291355800390246840133/100000000000000000000000000000000000:ℚ) 17 164402046875833458202962919998732083583 164402046875833458202963056316755361370
    FearlessGridWitness.S log_receipt_node_596
  have hE := exp_actual_node_596
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_597_value :
    gridNode 597 = (((13623934339054787871297182916398051776935/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 597
       (certifiedNodeIntegers.getD 617 0) =
       13623934339054787871297182916398051776935 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_597 :
    (165230963202229167443434679174431436816:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 597))^3 ∧
    (Real.log (gridNode 597))^3 ≤
        (165230963202229167443434815950281506675:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((5914616660/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 597) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 597) ≤
        (((5914697242/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_597_value]
  have hL := validLogNode_sound (13623934339054787871297182916398051776935/100000000000000000000000000000000000:ℚ) 17 165230963202229167443434679174431436816 165230963202229167443434815950281506675
    FearlessGridWitness.S log_receipt_node_597
  have hE := exp_actual_node_597
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_598_value :
    gridNode 598 = (((13896413025835883628723126574726012812473/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 598
       (certifiedNodeIntegers.getD 617 0) =
       13896413025835883628723126574726012812473 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_598 :
    (166062661124429733954639390123569432365:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 598))^3 ∧
    (Real.log (gridNode 598))^3 ≤
        (166062661124429733954639527358013816161:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((1850824050/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 598) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 598) ≤
        (((1850849771/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_598_value]
  have hL := validLogNode_sound (13896413025835883628723126574726012812473/100000000000000000000000000000000000:ℚ) 17 166062661124429733954639390123569432365 166062661124429733954639527358013816161
    FearlessGridWitness.S log_receipt_node_598
  have hE := exp_actual_node_598
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_599_value :
    gridNode 599 = (((14174341286352601301297589106220533068722/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 599
       (certifiedNodeIntegers.getD 617 0) =
       14174341286352601301297589106220533068722 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_599 :
    (166897145301724613108889838360005706240:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 599))^3 ∧
    (Real.log (gridNode 599))^3 ≤
        (166897145301724613108889976053811925814:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((565864484/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 599) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 599) ≤
        (((565872506/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_599_value]
  have hL := validLogNode_sound (14174341286352601301297589106220533068722/100000000000000000000000000000000000:ℚ) 17 166897145301724613108889838360005706240 166897145301724613108889976053811925814
    FearlessGridWitness.S log_receipt_node_599
  have hE := exp_actual_node_599
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

#print axioms real_node_pair_592
#print axioms real_node_pair_593
#print axioms real_node_pair_594
#print axioms real_node_pair_595
#print axioms real_node_pair_596
#print axioms real_node_pair_597
#print axioms real_node_pair_598
#print axioms real_node_pair_599
end GPT6WitnessBridge
