import GridOriginalIndex
import LogReceipt_034
import ExpReceipt_034
/-! Exact original E2605 signed heat-kernel endpoint data:
    block 34, nodes 272 through 279.
    True real log-cube + true exp(-C*t) on the ACTUAL gridNode i.
    All numeric data are checked against the original 617 rows.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem real_grid_node_272_value :
    gridNode 272 = (((21839702556297975714528717953707434347/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 272
       (certifiedNodeIntegers.getD 617 0) =
       21839702556297975714528717953707434347 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_272 :
    (15626983488337355240263390103817249483:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 272))^3 ∧
    (Real.log (gridNode 272))^3 ≤
        (15626983488337355240263401794720140258:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((91108397128986755244854879635535213/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 272) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 272) ≤
        (((91108399118767070651103110916205211/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_272_value]
  have hL := validLogNode_sound (21839702556297975714528717953707434347/100000000000000000000000000000000000:ℚ) 7 15626983488337355240263390103817249483 15626983488337355240263401794720140258
    FearlessGridWitness.S log_receipt_node_272
  have hE := exp_actual_node_272
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_273_value :
    gridNode 273 = (((22276496607423935228819292312781583033/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 273
       (certifiedNodeIntegers.getD 617 0) =
       22276496607423935228819292312781583033 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_273 :
    (15799974363784661031416079517596625242:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 273))^3 ∧
    (Real.log (gridNode 273))^3 ≤
        (15799974363784661031416091294664654886:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((90938874374427409510739757997391194/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 273) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 273) ≤
        (((90938876400226958559481693126343019/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_273_value]
  have hL := validLogNode_sound (22276496607423935228819292312781583033/100000000000000000000000000000000000:ℚ) 7 15799974363784661031416079517596625242 15799974363784661031416091294664654886
    FearlessGridWitness.S log_receipt_node_273
  have hE := exp_actual_node_273
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_274_value :
    gridNode 274 = (((22722026539572413933395678159037214693/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 274
       (certifiedNodeIntegers.getD 617 0) =
       22722026539572413933395678159037214693 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_274 :
    (15974237225253283463959214214559204345:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 274))^3 ∧
    (Real.log (gridNode 274))^3 ≤
        (15974237225253283463959226078291840866:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((90766286112688990925832994153198646/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 274) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 274) ≤
        (((90766288175082976307660624193925415/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_274_value]
  have hL := validLogNode_sound (22722026539572413933395678159037214693/100000000000000000000000000000000000:ℚ) 7 15974237225253283463959214214559204345 15974237225253283463959226078291840866
    FearlessGridWitness.S log_receipt_node_274
  have hE := exp_actual_node_274
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_275_value :
    gridNode 275 = (((23176467070363862212063591722217958986/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 275
       (certifiedNodeIntegers.getD 617 0) =
       23176467070363862212063591722217958986 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_275 :
    (16149776732032677910205579707883149107:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 275))^3 ∧
    (Real.log (gridNode 275))^3 ≤
        (16149776732032677910205591659463882761:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((90590583519826924628076393061419706/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 275) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 275) ≤
        (((90590585619396624790696208809654672/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_275_value]
  have hL := validLogNode_sound (23176467070363862212063591722217958986/100000000000000000000000000000000000:ℚ) 7 16149776732032677910205579707883149107 16149776732032677910205591659463882761
    FearlessGridWitness.S log_receipt_node_275
  have hE := exp_actual_node_275
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_276_value :
    gridNode 276 = (((23639996411771139456304863556662318165/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 276
       (certifiedNodeIntegers.getD 617 0) =
       23639996411771139456304863556662318165 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_276 :
    (16326597543412299742467961508434578572:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 276))^3 ∧
    (Real.log (gridNode 276))^3 ≤
        (16326597543412299742467973552052420034:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((90411717261888755934810926007359976/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 276) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 276) ≤
        (((90411719399221452851196449275446871/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_276_value]
  have hL := validLogNode_sound (23639996411771139456304863556662318165/100000000000000000000000000000000000:ℚ) 7 16326597543412299742467961508434578572 16326597543412299742467973552052420034
    FearlessGridWitness.S log_receipt_node_276
  have hE := exp_actual_node_276
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_277_value :
    gridNode 277 = (((24112796340006562245430960827795564528/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 277
       (certifiedNodeIntegers.getD 617 0) =
       24112796340006562245430960827795564528 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_277 :
    (16504704318681604333059145117616366396:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 277))^3 ∧
    (Real.log (gridNode 277))^3 ≤
        (16504704318681604333059157269970534089:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((90229637501340148331799938160726079/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 277) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 277) ≤
        (((90229639677029047465205077568665253/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_277_value]
  have hL := validLogNode_sound (24112796340006562245430960827795564528/100000000000000000000000000000000000:ℚ) 7 16504704318681604333059145117616366396 16504704318681604333059157269970534089
    FearlessGridWitness.S log_receipt_node_277
  have hE := exp_actual_node_277
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_278_value :
    gridNode 278 = (((24595052266806693490339580044351475818/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 278
       (certifiedNodeIntegers.getD 617 0) =
       24595052266806693490339580044351475818 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_278 :
    (16684101717130047054291916000025588223:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 278))^3 ∧
    (Real.log (gridNode 278))^3 ≤
        (16684101717130047054291928327303566220:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((90044293904163627553299753589380167/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 278) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 278) ≤
        (((90044296118807769688551616470970761/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_278_value]
  have hL := validLogNode_sound (24595052266806693490339580044351475818/100000000000000000000000000000000000:ℚ) 7 16684101717130047054291916000025588223 16684101717130047054291928327303566220
    FearlessGridWitness.S log_receipt_node_278
  have hE := exp_actual_node_278
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_279_value :
    gridNode 279 = (((25086953312142827360146371645238505334/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 279
       (certifiedNodeIntegers.getD 617 0) =
       25086953312142827360146371645238505334 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_279 :
    (16864794398047083278479059483831306038:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 279))^3 ∧
    (Real.log (gridNode 279))^3 ≤
        (16864794398047083278479072238818027551:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((89855635647658372582922288717407936/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 279) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 279) ≤
        (((89855637901862537184201805535423964/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_279_value]
  have hL := validLogNode_sound (25086953312142827360146371645238505334/100000000000000000000000000000000000:ℚ) 7 16864794398047083278479059483831306038 16864794398047083278479072238818027551
    FearlessGridWitness.S log_receipt_node_279
  have hE := exp_actual_node_279
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

#print axioms real_node_pair_272
#print axioms real_node_pair_273
#print axioms real_node_pair_274
#print axioms real_node_pair_275
#print axioms real_node_pair_276
#print axioms real_node_pair_277
#print axioms real_node_pair_278
#print axioms real_node_pair_279
end GPT6WitnessBridge
