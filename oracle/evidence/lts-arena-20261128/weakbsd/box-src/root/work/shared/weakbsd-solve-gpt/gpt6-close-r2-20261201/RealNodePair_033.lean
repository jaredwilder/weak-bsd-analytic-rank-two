import GridOriginalIndex
import LogReceipt_033
import ExpReceipt_033
/-! Exact original E2605 signed heat-kernel endpoint data:
    block 33, nodes 264 through 271.
    True real log-cube + true exp(-C*t) on the ACTUAL gridNode i.
    All numeric data are checked against the original 617 rows.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem real_grid_node_264_value :
    gridNode 264 = (((18639975841456387387779822984613375773/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 264
       (certifiedNodeIntegers.getD 617 0) =
       18639975841456387387779822984613375773 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_264 :
    (14288288866791663323563643331255824800:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 264))^3 ∧
    (Real.log (gridNode 264))^3 ≤
        (14288288866791663323563654344562500939:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((92359907450624474372605706524539409/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 264) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 264) ≤
        (((92359909172210934016558664614152911/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_264_value]
  have hL := validLogNode_sound (18639975841456387387779822984613375773/100000000000000000000000000000000000:ℚ) 7 14288288866791663323563643331255824800 14288288866791663323563654344562500939
    FearlessGridWitness.S log_receipt_node_264
  have hE := exp_actual_node_264
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_265_value :
    gridNode 265 = (((19012775358285515135535419444305643288/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 265
       (certifiedNodeIntegers.getD 617 0) =
       19012775358285515135535419444305643288 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_265 :
    (14451271588488829386853048977098551131:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 265))^3 ∧
    (Real.log (gridNode 265))^3 ≤
        (14451271588488829386853060073997388043:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((92213213926131224606392128633518898/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 265) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 265) ≤
        (((92213215679360362716326400804997806/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_265_value]
  have hL := validLogNode_sound (19012775358285515135535419444305643288/100000000000000000000000000000000000:ℚ) 7 14451271588488829386853048977098551131 14451271588488829386853060073997388043
    FearlessGridWitness.S log_receipt_node_265
  have hE := exp_actual_node_265
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_266_value :
    gridNode 266 = (((19393030865451225438246127833191756153/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 266
       (certifiedNodeIntegers.getD 617 0) =
       19393030865451225438246127833191756153 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_266 :
    (14615489021891669113030615795430200578:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 266))^3 ∧
    (Real.log (gridNode 266))^3 ≤
        (14615489021891669113030626976237236598:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((92063826555520315019621615977853908/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 266) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 266) ≤
        (((92063828340916962314501349847631944/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_266_value]
  have hL := validLogNode_sound (19393030865451225438246127833191756153/100000000000000000000000000000000000:ℚ) 7 14615489021891669113030615795430200578 14615489021891669113030626976237236598
    FearlessGridWitness.S log_receipt_node_266
  have hE := exp_actual_node_266
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_267_value :
    gridNode 267 = (((19780891482760249947011050389855591276/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 267
       (certifiedNodeIntegers.getD 617 0) =
       19780891482760249947011050389855591276 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_267 :
    (14780945826289637874409129300110408202:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 267))^3 ∧
    (Real.log (gridNode 267))^3 ≤
        (14780945826289637874409140565141682251:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((91911700754249436078002634795000577/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 267) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 267) ≤
        (((91911702572344832675517959259898561/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_267_value]
  have hL := validLogNode_sound (19780891482760249947011050389855591276/100000000000000000000000000000000000:ℚ) 7 14780945826289637874409129300110408202 14780945826289637874409140565141682251
    FearlessGridWitness.S log_receipt_node_267
  have hE := exp_actual_node_267
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_268_value :
    gridNode 268 = (((20176509312415454945951271397652703101/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 268
       (certifiedNodeIntegers.getD 617 0) =
       20176509312415454945951271397652703101 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_268 :
    (14947646660972191043301375004998806277:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 268))^3 ∧
    (Real.log (gridNode 268))^3 ≤
        (14947646660972191043301386354570360661:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((91756791397435217947237383976451788/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 268) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 268) ≤
        (((91756793248766992731657698965440609/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_268_value]
  have hL := validLogNode_sound (20176509312415454945951271397652703101/100000000000000000000000000000000000:ℚ) 7 14947646660972191043301375004998806277 14947646660972191043301386354570360661
    FearlessGridWitness.S log_receipt_node_268
  have hE := exp_actual_node_268
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_269_value :
    gridNode 269 = (((20580039498663764044870296825605757163/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 269
       (certifiedNodeIntegers.getD 617 0) =
       20580039498663764044870296825605757163 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_269 :
    (15115596185228783992020138423955006110:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 269))^3 ∧
    (Real.log (gridNode 269))^3 ≤
        (15115596185228783992020149858382907320:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((91599052821824796558482600186048018/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 269) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 269) ≤
        (((91599054706936941069666557793473504/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_269_value]
  have hL := validLogNode_sound (20580039498663764044870296825605757163/100000000000000000000000000000000000:ℚ) 7 15115596185228783992020138423955006110 15115596185228783992020149858382907320
    FearlessGridWitness.S log_receipt_node_269
  have hE := exp_actual_node_269
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_270_value :
    gridNode 270 = (((20991640288637039325767702762117872306/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 270
       (certifiedNodeIntegers.getD 617 0) =
       20991640288637039325767702762117872306 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_270 :
    (15284799058348872092878205070838482277:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 270))^3 ∧
    (Real.log (gridNode 270))^3 ≤
        (15284799058348872092878216590438958308:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((91438438828240920999341129985367678/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 270) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 270) ≤
        (((91438440747683757582443360419186435/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_270_value]
  have hL := validLogNode_sound (20991640288637039325767702762117872306/100000000000000000000000000000000000:ℚ) 7 15284799058348872092878205070838482277 15284799058348872092878216590438958308
    FearlessGridWitness.S log_receipt_node_270
  have hE := exp_actual_node_270
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_271_value :
    gridNode 271 = (((21411473094409780112283056817360229752/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 271
       (certifiedNodeIntegers.getD 617 0) =
       21411473094409780112283056817360229752 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_271 :
    (15455259939621910718188360459507883962:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 271))^3 ∧
    (Real.log (gridNode 271))^3 ≤
        (15455259939621910718188372064598151810:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((91274902684522945027189020954820106/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 271) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 271) ≤
        (((91274904638853088974266641195483621/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_271_value]
  have hL := validLogNode_sound (21411473094409780112283056817360229752/100000000000000000000000000000000000:ℚ) 7 15455259939621910718188360459507883962 15455259939621910718188372064598151810
    FearlessGridWitness.S log_receipt_node_271
  have hE := exp_actual_node_271
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

#print axioms real_node_pair_264
#print axioms real_node_pair_265
#print axioms real_node_pair_266
#print axioms real_node_pair_267
#print axioms real_node_pair_268
#print axioms real_node_pair_269
#print axioms real_node_pair_270
#print axioms real_node_pair_271
end GPT6WitnessBridge
