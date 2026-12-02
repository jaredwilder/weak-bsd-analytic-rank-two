import GridOriginalIndex
import LogReceipt_066
import ExpReceipt_066
/-! Exact original E2605 signed heat-kernel endpoint data:
    block 66, nodes 528 through 535.
    True real log-cube + true exp(-C*t) on the ACTUAL gridNode i.
    All numeric data are checked against the original 617 rows.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem real_grid_node_528_value :
    gridNode 528 = (((3474486993700777570459142875686242266153/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 528
       (certifiedNodeIntegers.getD 617 0) =
       3474486993700777570459142875686242266153 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_528 :
    (114306310934333306588509140387290968394:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 528))^3 ∧
    (Real.log (gridNode 528))^3 ≤
        (114306310934333306588509234787062478117:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((36823977749033834606272644638/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 528) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 528) ≤
        (((36824105693687850840600478448/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_528_value]
  have hL := validLogNode_sound (3474486993700777570459142875686242266153/100000000000000000000000000000000000:ℚ) 15 114306310934333306588509140387290968394 114306310934333306588509234787062478117
    FearlessGridWitness.S log_receipt_node_528
  have hE := exp_actual_node_528
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_529_value :
    gridNode 529 = (((3543976733574793121868325733199967111476/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 529
       (certifiedNodeIntegers.getD 617 0) =
       3543976733574793121868325733199967111476 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_529 :
    (114957009439061024864934994531357744647:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 529))^3 ∧
    (Real.log (gridNode 529))^3 ≤
        (114957009439061024864935089289042759044:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((27381252706613606242246753986/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 529) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 529) ≤
        (((27381349745308085948879182364/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_529_value]
  have hL := validLogNode_sound (3543976733574793121868325733199967111476/100000000000000000000000000000000000:ℚ) 15 114957009439061024864934994531357744647 114957009439061024864935089289042759044
    FearlessGridWitness.S log_receipt_node_529
  have hE := exp_actual_node_529
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_530_value :
    gridNode 530 = (((3614856268246288984305692247863966453705/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 530
       (certifiedNodeIntegers.getD 617 0) =
       3614856268246288984305692247863966453705 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_530 :
    (115610172707910635094824385506497802470:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 530))^3 ∧
    (Real.log (gridNode 530))^3 ≤
        (115610172707910635094824480622773546705:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((20239621182789360535354931525/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 530) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 530) ≤
        (((20239694346243097676848419735/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_530_value]
  have hL := validLogNode_sound (3614856268246288984305692247863966453705/100000000000000000000000000000000000:ℚ) 15 115610172707910635094824385506497802470 115610172707910635094824480622773546705
    FearlessGridWitness.S log_receipt_node_530
  have hE := exp_actual_node_530
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_531_value :
    gridNode 531 = (((3687153393611214763991806092821245782779/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 531
       (certifiedNodeIntegers.getD 617 0) =
       3687153393611214763991806092821245782779 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_531 :
    (116265805400171592650490098826570777423:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 531))^3 ∧
    (Real.log (gridNode 531))^3 ≤
        (116265805400171592650490194302114477003:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((14870529309854493093360510602/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 531) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 531) ≤
        (((14870584139878186010237374256/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_531_value]
  have hL := validLogNode_sound (3687153393611214763991806092821245782779/100000000000000000000000000000000000:ℚ) 15 116265805400171592650490098826570777423 116265805400171592650490194302114477003
    FearlessGridWitness.S log_receipt_node_531
  have hE := exp_actual_node_531
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_532_value :
    gridNode 532 = (((3760896461483439059271642214677670698434/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 532
       (certifiedNodeIntegers.getD 617 0) =
       3760896461483439059271642214677670698434 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_532 :
    (116923912175133352904244920005436305413:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 532))^3 ∧
    (Real.log (gridNode 532))^3 ≤
        (116923912175133352904245015840925184859:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((10858578012894028772882205514/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 532) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 532) ≤
        (((10858618850958448025756595690/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_532_value]
  have hL := validLogNode_sound (3760896461483439059271642214677670698434/100000000000000000000000000000000000:ℚ) 15 116923912175133352904244920005436305413 116923912175133352904245015840925184859
    FearlessGridWitness.S log_receipt_node_532
  have hE := exp_actual_node_532
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_533_value :
    gridNode 533 = (((3836114390713107840457075058971224112402/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 533
       (certifiedNodeIntegers.getD 617 0) =
       3836114390713107840457075058971224112402 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_533 :
    (117584497692085371228401634556954021359:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 533))^3 ∧
    (Real.log (gridNode 533))^3 ≤
        (117584497692085371228401730753065306177:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((7879314127090250849056990262/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 533) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 533) ≤
        (((7879344353098537904673085065/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_533_value]
  have hL := validLogNode_sound (3836114390713107840457075058971224112402/100000000000000000000000000000000000:ℚ) 15 117584497692085371228401634556954021359 117584497692085371228401730753065306177
    FearlessGridWitness.S log_receipt_node_533
  have hE := exp_actual_node_533
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_534_value :
    gridNode 534 = (((3912836678527369997266216560150648594650/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 534
       (certifiedNodeIntegers.getD 617 0) =
       3912836678527369997266216560150648594650 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_534 :
    (118247566610317102995273027994983561155:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 534))^3 ∧
    (Real.log (gridNode 534))^3 ≤
        (118247566610317102995273124552394476842:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((5680913587680087171501556654/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 534) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 534) ≤
        (((5680935816210628867105171939/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_534_value]
  have hL := validLogNode_sound (3912836678527369997266216560150648594650/100000000000000000000000000000000000:ℚ) 15 118247566610317102995273027994983561155 118247566610317102995273124552394476842
    FearlessGridWitness.S log_receipt_node_534
  have hE := exp_actual_node_534
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_535_value :
    gridNode 535 = (((3991093412097917397211540891353661566543/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 535
       (certifiedNodeIntegers.getD 617 0) =
       3991093412097917397211540891353661566543 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_535 :
    (118913123589118003577171885833384560717:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 535))^3 ∧
    (Real.log (gridNode 535))^3 ≤
        (118913123589118003577171982752772331781:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((4069176680043825287204454076/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 535) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 535) ≤
        (((4069192920540474320625524933/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_535_value]
  have hL := validLogNode_sound (3991093412097917397211540891353661566543/100000000000000000000000000000000000:ℚ) 15 118913123589118003577171885833384560717 118913123589118003577171982752772331781
    FearlessGridWitness.S log_receipt_node_535
  have hE := exp_actual_node_535
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

#print axioms real_node_pair_528
#print axioms real_node_pair_529
#print axioms real_node_pair_530
#print axioms real_node_pair_531
#print axioms real_node_pair_532
#print axioms real_node_pair_533
#print axioms real_node_pair_534
#print axioms real_node_pair_535
end GPT6WitnessBridge
