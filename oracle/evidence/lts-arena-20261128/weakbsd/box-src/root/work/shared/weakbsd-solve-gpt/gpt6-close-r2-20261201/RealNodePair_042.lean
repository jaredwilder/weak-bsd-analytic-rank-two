import GridOriginalIndex
import LogReceipt_042
import ExpReceipt_042
/-! Exact original E2605 signed heat-kernel endpoint data:
    block 42, nodes 336 through 343.
    True real log-cube + true exp(-C*t) on the ACTUAL gridNode i.
    All numeric data are checked against the original 617 rows.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem real_grid_node_336_value :
    gridNode 336 = (((77563556063868951234090340862227946311/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 336
       (certifiedNodeIntegers.getD 617 0) =
       77563556063868951234090340862227946311 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_336 :
    (29456847971807906957068848229970666931:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 336))^3 ∧
    (Real.log (gridNode 336))^3 ≤
        (29456847971807906957068871166774653862:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((71840931152636830782323519231177744/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 336) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 336) ≤
        (((71840936724875138021726198481002836/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_336_value]
  have hL := validLogNode_sound (77563556063868951234090340862227946311/100000000000000000000000000000000000:ℚ) 9 29456847971807906957068848229970666931 29456847971807906957068871166774653862
    FearlessGridWitness.S log_receipt_node_336
  have hE := exp_actual_node_336
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_337_value :
    gridNode 337 = (((79114827185146330258772147679472505237/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 337
       (certifiedNodeIntegers.getD 617 0) =
       79114827185146330258772147679472505237 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_337 :
    (29720639080161508379785631690007102935:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 337))^3 ∧
    (Real.log (gridNode 337))^3 ≤
        (29720639080161508379785654763542853380:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((71367320563122233783814488099421063/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 337) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 337) ≤
        (((71367326209335690151768076877968497/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_337_value]
  have hL := validLogNode_sound (79114827185146330258772147679472505237/100000000000000000000000000000000000:ℚ) 9 29720639080161508379785631690007102935 29720639080161508379785654763542853380
    FearlessGridWitness.S log_receipt_node_337
  have hE := exp_actual_node_337
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_338_value :
    gridNode 338 = (((80697123728849256863947590633061955341/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 338
       (certifiedNodeIntegers.getD 617 0) =
       80697123728849256863947590633061955341 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_338 :
    (29986000369061570271911133320336359185:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 338))^3 ∧
    (Real.log (gridNode 338))^3 ≤
        (29986000369061570271911156531010214168:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((70887454185734226058204547684470085/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 338) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 338) ≤
        (((70887459906148118118003247061358734/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_338_value]
  have hL := validLogNode_sound (80697123728849256863947590633061955341/100000000000000000000000000000000000:ℚ) 9 29986000369061570271911133320336359185 29986000369061570271911156531010214168
    FearlessGridWitness.S log_receipt_node_338
  have hE := exp_actual_node_338
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_339_value :
    gridNode 339 = (((82311066203426242001226542445723194447/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 339
       (certifiedNodeIntegers.getD 617 0) =
       82311066203426242001226542445723194447 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_339 :
    (30252936497797548005758138634818033143:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 339))^3 ∧
    (Real.log (gridNode 339))^3 ≤
        (30252936497797548005758161983036371930:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((70401314345185982950726993340439386/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 339) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 339) ≤
        (((70401320139993467313939996520354063/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_339_value]
  have hL := validLogNode_sound (82311066203426242001226542445723194447/100000000000000000000000000000000000:ℚ) 9 30252936497797548005758138634818033143 30252936497797548005758161983036371930
    FearlessGridWitness.S log_receipt_node_339
  have hE := exp_actual_node_339
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_340_value :
    gridNode 340 = (((83957287527494766841251073294637658335/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 340
       (certifiedNodeIntegers.getD 617 0) =
       83957287527494766841251073294637658335 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_340 :
    (30521452125658896953639433147311507748:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 340))^3 ∧
    (Real.log (gridNode 340))^3 ≤
        (30521452125658896953639456633480962919:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((69908886138108853561160200537356083/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 340) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 340) ≤
        (((69908892007469554173056974016272062/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_340_value]
  have hL := validLogNode_sound (83957287527494766841251073294637658335/100000000000000000000000000000000000:ℚ) 9 30521452125658896953639433147311507748 30521452125658896953639456633480962919
    FearlessGridWitness.S log_receipt_node_340
  have hE := exp_actual_node_340
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_341_value :
    gridNode 341 = (((85636433278044662178076094760530411501/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 341
       (certifiedNodeIntegers.getD 617 0) =
       85636433278044662178076094760530411501 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_341 :
    (30791551911935072487867802371674873415:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 341))^3 ∧
    (Real.log (gridNode 341))^3 ≤
        (30791551911935072487867825996203626826:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((69410157552545384986201657793922577/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 341) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 341) ≤
        (((69410163496583965566450328440918586/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_341_value]
  have hL := validLogNode_sound (85636433278044662178076094760530411501/100000000000000000000000000000000000:ℚ) 9 30791551911935072487867802371674873415 30791551911935072487867825996203626826
    FearlessGridWitness.S log_receipt_node_341
  have hE := exp_actual_node_341
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_342_value :
    gridNode 342 = (((87349161943605555421637616655741019731/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 342
       (certifiedNodeIntegers.getD 617 0) =
       87349161943605555421637616655741019731 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_342 :
    (31063240515915529980756031821759008493:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 342))^3 ∧
    (Real.log (gridNode 342))^3 ≤
        (31063240515915529980756055585064025596:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((68905119589498818412827795369574579/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 342) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 342) ≤
        (((68905125608303531048237584433668094/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_342_value]
  have hL := validLogNode_sound (87349161943605555421637616655741019731/100000000000000000000000000000000000:ℚ) 9 31063240515915529980756031821759008493 31063240515915529980756055585064025596
    FearlessGridWitness.S log_receipt_node_342
  have hE := exp_actual_node_342
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_343_value :
    gridNode 343 = (((89096145182477666530070368988855840125/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 343
       (certifiedNodeIntegers.getD 617 0) =
       89096145182477666530070368988855840125 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_343 :
    (31336522596889724804616907011377308896:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 343))^3 ∧
    (Real.log (gridNode 343))^3 ≤
        (31336522596889724804616930913921943987:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((68393766386450011474693983109047695/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 343) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 343) ≤
        (((68393772480071222477381156379668732/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_343_value]
  have hL := validLogNode_sound (89096145182477666530070368988855840125/100000000000000000000000000000000000:ℚ) 9 31336522596889724804616907011377308896 31336522596889724804616930913921943987
    FearlessGridWitness.S log_receipt_node_343
  have hE := exp_actual_node_343
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

#print axioms real_node_pair_336
#print axioms real_node_pair_337
#print axioms real_node_pair_338
#print axioms real_node_pair_339
#print axioms real_node_pair_340
#print axioms real_node_pair_341
#print axioms real_node_pair_342
#print axioms real_node_pair_343
end GPT6WitnessBridge
