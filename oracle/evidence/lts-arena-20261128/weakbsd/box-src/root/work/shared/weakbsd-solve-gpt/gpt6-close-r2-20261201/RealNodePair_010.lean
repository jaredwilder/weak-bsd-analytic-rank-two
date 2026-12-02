import GridOriginalIndex
import LogReceipt_010
import ExpReceipt_010
/-! Exact original E2605 signed heat-kernel endpoint data:
    block 10, nodes 80 through 87.
    True real log-cube + true exp(-C*t) on the ACTUAL gridNode i.
    All numeric data are checked against the original 617 rows.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem real_grid_node_080_value :
    gridNode 80 = (((487543915609638964874565474833546830/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 80
       (certifiedNodeIntegers.getD 617 0) =
       487543915609638964874565474833546830 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_080 :
    (397592700191770691030515734689355990:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 80))^3 ∧
    (Real.log (gridNode 80))^3 ≤
        (397592700191770691030516023638763744:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99792336749348025134262264690872892/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 80) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 80) ≤
        (((99792336798001171752735344244222489/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_080_value]
  have hL := validLogNode_sound (487543915609638964874565474833546830/100000000000000000000000000000000000:ℚ) 2 397592700191770691030515734689355990 397592700191770691030516023638763744
    FearlessGridWitness.S log_receipt_node_080
  have hE := exp_actual_node_080
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_081_value :
    gridNode 81 = (((497294793921831744172056784330217766/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 81
       (certifiedNodeIntegers.getD 617 0) =
       497294793921831744172056784330217766 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_081 :
    (412689574575419546507711551651633737:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 81))^3 ∧
    (Real.log (gridNode 81))^3 ≤
        (412689574575419546507711847869925030:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99788187885972572910174519914759197/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 81) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 81) ≤
        (((99788187935596719253101192264050439/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_081_value]
  have hL := validLogNode_sound (497294793921831744172056784330217766/100000000000000000000000000000000000:ℚ) 2 412689574575419546507711551651633737 412689574575419546507711847869925030
    FearlessGridWitness.S log_receipt_node_081
  have hE := exp_actual_node_081
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_082_value :
    gridNode 82 = (((507240689800268379055497920016822121/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 82
       (certifiedNodeIntegers.getD 617 0) =
       507240689800268379055497920016822121 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_082 :
    (428163851404953559320533991154534694:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 82))^3 ∧
    (Real.log (gridNode 82))^3 ≤
        (428163851404953559320534294732006208:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99783956223027595309429832069473447/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 82) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 82) ≤
        (((99783956273642078107834994665777059/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_082_value]
  have hL := validLogNode_sound (507240689800268379055497920016822121/100000000000000000000000000000000000:ℚ) 2 428163851404953559320533991154534694 428163851404953559320534294732006208
    FearlessGridWitness.S log_receipt_node_082
  have hE := exp_actual_node_082
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_083_value :
    gridNode 83 = (((517385503596273746636607878417158563/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 83
       (certifiedNodeIntegers.getD 617 0) =
       517385503596273746636607878417158563 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_083 :
    (444020189969828101781768567057694417:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 83))^3 ∧
    (Real.log (gridNode 83))^3 ≤
        (444020189969828101781768878084642857:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99779640111692859364190424286000599/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 83) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 83) ≤
        (((99779640163317398725388484503609940/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_083_value]
  have hL := validLogNode_sound (517385503596273746636607878417158563/100000000000000000000000000000000000:ℚ) 2 444020189969828101781768567057694417 444020189969828101781768878084642857
    FearlessGridWitness.S log_receipt_node_083
  have hE := exp_actual_node_083
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_084_value :
    gridNode 84 = (((527733213668199221569340035985501734/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 84
       (certifiedNodeIntegers.getD 617 0) =
       527733213668199221569340035985501734 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_084 :
    (460263249559498546204200793220748487:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 84))^3 ∧
    (Real.log (gridNode 84))^3 ≤
        (460263249559498546204201111787470536:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99775237870460962636367343081851050/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 84) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 84) ≤
        (((99775237923115669576148539814773834/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_084_value]
  have hL := validLogNode_sound (527733213668199221569340035985501734/100000000000000000000000000000000000:ℚ) 2 460263249559498546204200793220748487 460263249559498546204201111787470536
    FearlessGridWitness.S log_receipt_node_084
  have hE := exp_actual_node_084
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_085_value :
    gridNode 85 = (((538287877941563206000726836705211768/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 85
       (certifiedNodeIntegers.getD 617 0) =
       538287877941563206000726836705211768 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_085 :
    (476897689463420264900616183503332477:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 85))^3 ∧
    (Real.log (gridNode 85))^3 ≤
        (476897689463420264900616509700124822:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99770747784495245605365246929471149/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 85) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 85) ≤
        (((99770747838200629725378589976738522/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_085_value]
  have hL := validLogNode_sound (538287877941563206000726836705211768/100000000000000000000000000000000000:ℚ) 2 476897689463420264900616183503332477 476897689463420264900616509700124822
    FearlessGridWitness.S log_receipt_node_085
  have hE := exp_actual_node_085
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_086_value :
    gridNode 86 = (((549053635500394470120741373439316003/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 86
       (certifiedNodeIntegers.getD 617 0) =
       549053635500394470120741373439316003 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_086 :
    (493928168971048630183800251765081958:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 86))^3 ∧
    (Real.log (gridNode 86))^3 ≤
        (493928168971048630183800585682241292:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99766168104975331404504607042410452/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 86) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 86) ≤
        (((99766168159752308717522562426590783/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_086_value]
  have hL := validLogNode_sound (549053635500394470120741373439316003/100000000000000000000000000000000000:ℚ) 2 493928168971048630183800251765081958 493928168971048630183800585682241292
    FearlessGridWitness.S log_receipt_node_086
  have hE := exp_actual_node_086
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_087_value :
    gridNode 87 = (((560034708210402359523156200908102323/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 87
       (certifiedNodeIntegers.getD 617 0) =
       560034708210402359523156200908102323 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_087 :
    (511359347371839014366538511865632513:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 87))^3 ∧
    (Real.log (gridNode 87))^3 ≤
        (511359347371839014366538853593455525:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99761497048430064295257596070160469/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 87) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 87) ≤
        (((99761497104299965201052585179028600/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_087_value]
  have hL := validLogNode_sound (560034708210402359523156200908102323/100000000000000000000000000000000000:ℚ) 2 511359347371839014366538511865632513 511359347371839014366538853593455525
    FearlessGridWitness.S log_receipt_node_087
  have hE := exp_actual_node_087
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

#print axioms real_node_pair_080
#print axioms real_node_pair_081
#print axioms real_node_pair_082
#print axioms real_node_pair_083
#print axioms real_node_pair_084
#print axioms real_node_pair_085
#print axioms real_node_pair_086
#print axioms real_node_pair_087
end GPT6WitnessBridge
