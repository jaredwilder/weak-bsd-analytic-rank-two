import GridOriginalIndex
import LogReceipt_008
import ExpReceipt_008
/-! Exact original E2605 signed heat-kernel endpoint data:
    block 8, nodes 64 through 71.
    True real log-cube + true exp(-C*t) on the ACTUAL gridNode i.
    All numeric data are checked against the original 617 rows.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem real_grid_node_064_value :
    gridNode 64 = (((355149324327687480512960334807820381/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 64
       (certifiedNodeIntegers.getD 617 0) =
       355149324327687480512960334807820381 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_064 :
    (203567462498186593807624111354028110:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 64))^3 ∧
    (Real.log (gridNode 64))^3 ≤
        (203567462498186593807624203833678148:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99848685884455200630665809619166593/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 64) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 64) ≤
        (((99848685919916393963834589967130505/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_064_value]
  have hL := validLogNode_sound (355149324327687480512960334807820381/100000000000000000000000000000000000:ℚ) 1 203567462498186593807624111354028110 203567462498186593807624203833678148
    FearlessGridWitness.S log_receipt_node_064
  have hE := exp_actual_node_064
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_065_value :
    gridNode 65 = (((362252310814241230123219541503976788/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 65
       (certifiedNodeIntegers.getD 617 0) =
       362252310814241230123219541503976788 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_065 :
    (213259561113603566453623855411750290:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 65))^3 ∧
    (Real.log (gridNode 65))^3 ≤
        (213259561113603566453623950866644341:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99845661938687614946062287605616081/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 65) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 65) ≤
        (((99845661974856936714680619282879179/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_065_value]
  have hL := validLogNode_sound (362252310814241230123219541503976788/100000000000000000000000000000000000:ℚ) 1 213259561113603566453623855411750290 213259561113603566453623950866644341
    FearlessGridWitness.S log_receipt_node_065
  have hE := exp_actual_node_065
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_066_value :
    gridNode 66 = (((369497357030526054725683932334056323/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 66
       (certifiedNodeIntegers.getD 617 0) =
       369497357030526054725683932334056323 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_066 :
    (223254513543619739430682000071847103:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 66))^3 ∧
    (Real.log (gridNode 66))^3 ≤
        (223254513543619739430682098777043090:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99842577608351461479897226567760525/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 66) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 66) ≤
        (((99842577645243030032113941237653287/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_066_value]
  have hL := validLogNode_sound (369497357030526054725683932334056323/100000000000000000000000000000000000:ℚ) 1 223254513543619739430682000071847103 223254513543619739430682098777043090
    FearlessGridWitness.S log_receipt_node_066
  have hE := exp_actual_node_066
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_067_value :
    gridNode 67 = (((376887304171136575820197610980737449/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 67
       (certifiedNodeIntegers.getD 617 0) =
       376887304171136575820197610980737449 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_067 :
    (233556979077690485051584058432311002:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 67))^3 ∧
    (Real.log (gridNode 67))^3 ≤
        (233556979077690485051584161427775831:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99839431689563946342369347280900839/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 67) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 67) ≤
        (((99839431727192160608918244542064936/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_067_value]
  have hL := validLogNode_sound (376887304171136575820197610980737449/100000000000000000000000000000000000:ℚ) 1 233556979077690485051584058432311002 233556979077690485051584161427775831
    FearlessGridWitness.S log_receipt_node_067
  have hE := exp_actual_node_067
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_068_value :
    gridNode 68 = (((384425050254559307336601563200352197/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 68
       (certifiedNodeIntegers.getD 617 0) =
       384425050254559307336601563200352197 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_068 :
    (244171617005271175629115541271795166:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 68))^3 ∧
    (Real.log (gridNode 68))^3 ≤
        (244171617005271175629115652692584510:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99836222954518300776240226444119629/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 68) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 68) ≤
        (((99836222992897845810133340972073607/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_068_value]
  have hL := validLogNode_sound (384425050254559307336601563200352197/100000000000000000000000000000000000:ℚ) 1 244171617005271175629115541271795166 244171617005271175629115652692584510
    FearlessGridWitness.S log_receipt_node_068
  have hE := exp_actual_node_068
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_069_value :
    gridNode 69 = (((392113551259650493483333594464359240/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 69
       (certifiedNodeIntegers.getD 617 0) =
       392113551259650493483333594464359240 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_069 :
    (255103086615817183476061950575086732:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 69))^3 ∧
    (Real.log (gridNode 69))^3 ≤
        (255103086615817183476062086489053851:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99832950151011499025316210058811122/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 69) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 69) ≤
        (((99832950190157351649431799600330950/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_069_value]
  have hL := validLogNode_sound (392113551259650493483333594464359240/100000000000000000000000000000000000:ℚ) 1 255103086615817183476061950575086732 255103086615817183476062086489053851
    FearlessGridWitness.S log_receipt_node_069
  have hE := exp_actual_node_069
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_070_value :
    gridNode 70 = (((399955822284843503353000266353646424/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 70
       (certifiedNodeIntegers.getD 617 0) =
       399955822284843503353000266353646424 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_070 :
    (266356047198783880905208756476410722:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 70))^3 ∧
    (Real.log (gridNode 70))^3 ≤
        (266356047198783880905208976903861531:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99829612001962780240034866538694694/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 70) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 70) ≤
        (((99829612041890214804641377304986489/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_070_value]
  have hL := validLogNode_sound (399955822284843503353000266353646424/100000000000000000000000000000000000:ℚ) 1 266356047198783880905208756476410722 266356047198783880905208976903861531
    FearlessGridWitness.S log_receipt_node_070
  have hE := exp_actual_node_070
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_071_value :
    gridNode 71 = (((407954938730540373420060271680719352/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 71
       (certifiedNodeIntegers.getD 617 0) =
       407954938730540373420060271680719352 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_071 :
    (277935158043626640229341609517030846:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 71))^3 ∧
    (Real.log (gridNode 71))^3 ≤
        (277935158043626640229341837109837796:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99826207204922800545546679675864454/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 71) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 71) ≤
        (((99826207245647394797840088431747361/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_071_value]
  have hL := validLogNode_sound (407954938730540373420060271680719352/100000000000000000000000000000000000:ℚ) 2 277935158043626640229341609517030846 277935158043626640229341837109837796
    FearlessGridWitness.S log_receipt_node_071
  have hE := exp_actual_node_071
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

#print axioms real_node_pair_064
#print axioms real_node_pair_065
#print axioms real_node_pair_066
#print axioms real_node_pair_067
#print axioms real_node_pair_068
#print axioms real_node_pair_069
#print axioms real_node_pair_070
#print axioms real_node_pair_071
end GPT6WitnessBridge
