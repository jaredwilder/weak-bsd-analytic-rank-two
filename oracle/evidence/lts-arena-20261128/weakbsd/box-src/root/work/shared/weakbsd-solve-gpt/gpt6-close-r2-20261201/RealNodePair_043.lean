import GridOriginalIndex
import LogReceipt_043
import ExpReceipt_043
/-! Exact original E2605 signed heat-kernel endpoint data:
    block 43, nodes 344 through 351.
    True real log-cube + true exp(-C*t) on the ACTUAL gridNode i.
    All numeric data are checked against the original 617 rows.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem real_grid_node_344_value :
    gridNode 344 = (((90878068086127219860671776368632956927/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 344
       (certifiedNodeIntegers.getD 617 0) =
       90878068086127219860671776368632956927 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_344 :
    (31611402814147112331763213454160839391:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 344))^3 ∧
    (Real.log (gridNode 344))^3 ≤
        (31611402814147112331763237496637813152:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((67876095342742659110286776301281547/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 344) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 344) ≤
        (((67876101511191353376862810621318869/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_344_value]
  have hL := validLogNode_sound (90878068086127219860671776368632956927/100000000000000000000000000000000000:ℚ) 9 31611402814147112331763213454160839391 31611402814147112331763237496637813152
    FearlessGridWitness.S log_receipt_node_344
  have hE := exp_actual_node_344
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_345_value :
    gridNode 345 = (((92695629447849764257885211896005616065/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 345
       (certifiedNodeIntegers.getD 617 0) =
       92695629447849764257885211896005616065 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_345 :
    (31887885826977147934507736662906882946:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 345))^3 ∧
    (Real.log (gridNode 345))^3 ≤
        (31887885826977147934507760847075240672:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((67352107246727126578461565056617305/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 345) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 345) ≤
        (((67352113489973391813732813874701109/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_345_value]
  have hL := validLogNode_sound (92695629447849764257885211896005616065/100000000000000000000000000000000000:ℚ) 9 31887885826977147934507736662906882946 31887885826977147934507760847075240672
    FearlessGridWitness.S log_receipt_node_345
  have hE := exp_actual_node_345
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_346_value :
    gridNode 346 = (((94549542036806759543042916133925728386/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 346
       (certifiedNodeIntegers.getD 617 0) =
       94549542036806759543042916133925728386 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_346 :
    (32165976294669286985163262146814255944:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 346))^3 ∧
    (Real.log (gridNode 346))^3 ≤
        (32165976294669286985163286479112547155:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((66821806404542168873098012326555768/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 346) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 346) ≤
        (((66821812722513661175371852232131305/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_346_value]
  have hL := validLogNode_sound (94549542036806759543042916133925728386/100000000000000000000000000000000000:ℚ) 9 32165976294669286985163262146814255944 32165976294669286985163286479112547155
    FearlessGridWitness.S log_receipt_node_346
  have hE := exp_actual_node_346
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_347_value :
    gridNode 347 = (((96440532877542894733903774456604242953/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 347
       (certifiedNodeIntegers.getD 617 0) =
       96440532877542894733903774456604242953 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_347 :
    (32445678876512984856042575400372045613:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 347))^3 ∧
    (Real.log (gridNode 347))^3 ≤
        (32445678876512984856042599906692455698:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((66285200770402287617969151553621698/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 347) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 347) ≤
        (((66285207162982680062407385797950220/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_347_value]
  have hL := validLogNode_sound (96440532877542894733903774456604242953/100000000000000000000000000000000000:ℚ) 9 32445678876512984856042575400372045613 32445678876512984856042599906692455698
    FearlessGridWitness.S log_receipt_node_347
  have hE := exp_actual_node_347
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_348_value :
    gridNode 348 = (((98369343535093752628581849945736327812/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 348
       (certifiedNodeIntegers.getD 617 0) =
       98369343535093752628581849945736327812 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_348 :
    (32726998231797696919458461860932013287:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 348))^3 ∧
    (Real.log (gridNode 348))^3 ≤
        (32726998231797696919458486644025052237:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((65742302078246468370054881943658875/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 348) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 348) ≤
        (((65742308545273884371605245965852777/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_348_value]
  have hL := validLogNode_sound (98369343535093752628581849945736327812/100000000000000000000000000000000000:ℚ) 9 32726998231797696919458461860932013287 32726998231797696919458486644025052237
    FearlessGridWitness.S log_receipt_node_348
  have hE := exp_actual_node_348
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_349_value :
    gridNode 349 = (((100336730405795627681153486944651054368/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 349
       (certifiedNodeIntegers.getD 617 0) =
       100336730405795627681153486944651054368 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_349 :
    (33009939019812878547723706754330066626:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 349))^3 ∧
    (Real.log (gridNode 349))^3 ≤
        (33009939019812878547723732206376301581:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((65193125974591548713659218790467473/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 349) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 349) ≤
        (((65193132515856982101911441197056916/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_349_value]
  have hL := validLogNode_sound (100336730405795627681153486944651054368/100000000000000000000000000000000000:ℚ) 9 33009939019812878547723706754330066626 33009939019812878547723732206376301581
    FearlessGridWitness.S log_receipt_node_349
  have hE := exp_actual_node_349
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_350_value :
    gridNode 350 = (((102343465013911540234776556683544075455/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 350
       (certifiedNodeIntegers.getD 617 0) =
       102343465013911540234776556683544075455 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_350 :
    (33294505899847985113151094558160023950:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 350))^3 ∧
    (Real.log (gridNode 350))^3 ≤
        (33294505899847985113151122112990123095:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((64637692152420493216074930093465323/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 350) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 350) ≤
        (((64637698767666217110885074716409428/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_350_value]
  have hL := validLogNode_sound (102343465013911540234776556683544075455/100000000000000000000000000000000000:ℚ) 9 33294505899847985113151094558160023950 33294505899847985113151122112990123095
    FearlessGridWitness.S log_receipt_node_350
  have hE := exp_actual_node_350
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_351_value :
    gridNode 351 = (((104390334314189771039472087817214956964/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 351
       (certifiedNodeIntegers.getD 617 0) =
       104390334314189771039472087817214956964 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_351 :
    (33580703531192471988053414049743778128:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 351))^3 ∧
    (Real.log (gridNode 351))^3 ≤
        (33580703531192471988053441861350015147:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((64076024485922400085754590534705011/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 351) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 351) ≤
        (((64076031174840366824588995663029766/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_351_value]
  have hL := validLogNode_sound (104390334314189771039472087817214956964/100000000000000000000000000000000000:ℚ) 10 33580703531192471988053414049743778128 33580703531192471988053441861350015147
    FearlessGridWitness.S log_receipt_node_351
  have hE := exp_actual_node_351
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

#print axioms real_node_pair_344
#print axioms real_node_pair_345
#print axioms real_node_pair_346
#print axioms real_node_pair_347
#print axioms real_node_pair_348
#print axioms real_node_pair_349
#print axioms real_node_pair_350
#print axioms real_node_pair_351
end GPT6WitnessBridge
