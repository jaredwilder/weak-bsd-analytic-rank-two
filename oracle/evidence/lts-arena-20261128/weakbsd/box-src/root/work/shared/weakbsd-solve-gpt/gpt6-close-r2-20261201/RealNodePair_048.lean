import GridOriginalIndex
import LogReceipt_048
import ExpReceipt_048
/-! Exact original E2605 signed heat-kernel endpoint data:
    block 48, nodes 384 through 391.
    True real log-cube + true exp(-C*t) on the ACTUAL gridNode i.
    All numeric data are checked against the original 617 rows.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem real_grid_node_384_value :
    gridNode 384 = (((200662378886859981413273298849299774517/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 384
       (certifiedNodeIntegers.getD 617 0) =
       200662378886859981413273298849299774517 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_384 :
    (43970571899608304262446793958094474603:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 384))^3 ∧
    (Real.log (gridNode 384))^3 ≤
        (43970571899608304262446828096612919484:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((42503445032811409450065854149020033/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 384) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 384) ≤
        (((42503453561654656329854689644573150/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_384_value]
  have hL := validLogNode_sound (200662378886859981413273298849299774517/100000000000000000000000000000000000:ℚ) 10 43970571899608304262446793958094474603 43970571899608304262446828096612919484
    FearlessGridWitness.S log_receipt_node_384
  have hE := exp_actual_node_384
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_385_value :
    gridNode 385 = (((204675626464597181041538764826285770007/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 385
       (certifiedNodeIntegers.getD 617 0) =
       204675626464597181041538764826285770007 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_385 :
    (44314987352697668185604106856681888209:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 385))^3 ∧
    (Real.log (gridNode 385))^3 ≤
        (44314987352697668185604143532391076308:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((41782326167817393175412009076257556/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 385) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 385) ≤
        (((41782334719642051896573830940061038/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_385_value]
  have hL := validLogNode_sound (204675626464597181041538764826285770007/100000000000000000000000000000000000:ℚ) 10 44314987352697668185604106856681888209 44314987352697668185604143532391076308
    FearlessGridWitness.S log_receipt_node_385
  have hE := exp_actual_node_385
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_386_value :
    gridNode 386 = (((208769138993889124662369540122811485407/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 386
       (certifiedNodeIntegers.getD 617 0) =
       208769138993889124662369540122811485407 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_386 :
    (44661196632227350449183844795107169299:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 386))^3 ∧
    (Real.log (gridNode 386))^3 ≤
        (44661196632227350449183881793182600515:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((41059387573258800272173072066584867/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 386) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 386) ≤
        (((41059396145192686335400749483365680/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_386_value]
  have hL := validLogNode_sound (208769138993889124662369540122811485407/100000000000000000000000000000000000:ℚ) 11 44661196632227350449183844795107169299 44661196632227350449183881793182600515
    FearlessGridWitness.S log_receipt_node_386
  have hE := exp_actual_node_386
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_387_value :
    gridNode 387 = (((212944521773766907155616930925267715115/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 387
       (certifiedNodeIntegers.getD 617 0) =
       212944521773766907155616930925267715115 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_387 :
    (45009204397486806425498791213108304626:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 387))^3 ∧
    (Real.log (gridNode 387))^3 ≤
        (45009204397486806425498828403131924260:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((40334875118276990955943974492438925/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 387) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 387) ≤
        (((40334883707368598322017674231959696/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_387_value]
  have hL := validLogNode_sound (212944521773766907155616930925267715115/100000000000000000000000000000000000:ℚ) 11 45009204397486806425498791213108304626 45009204397486806425498828403131924260
    FearlessGridWitness.S log_receipt_node_387
  have hE := exp_actual_node_387
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_388_value :
    gridNode 388 = (((217203412209242245298729269543773069417/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 388
       (certifiedNodeIntegers.getD 617 0) =
       217203412209242245298729269543773069417 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_388 :
    (45359015307765491486861731494294186389:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 388))^3 ∧
    (Real.log (gridNode 388))^3 ≤
        (45359015307765491486861768876762626591:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((39609041313456296710168427861418866/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 388) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 388) ≤
        (((39609049916676158654043501946927648/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_388_value]
  have hL := validLogNode_sound (217203412209242245298729269543773069417/100000000000000000000000000000000000:ℚ) 11 45359015307765491486861731494294186389 45359015307765491486861768876762626591
    FearlessGridWitness.S log_receipt_node_388
  have hE := exp_actual_node_388
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_389_value :
    gridNode 389 = (((221547480453427090204703854934648530805/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 389
       (certifiedNodeIntegers.getD 617 0) =
       221547480453427090204703854934648530805 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_389 :
    (45710634022352861005585451152524450334:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 389))^3 ∧
    (Real.log (gridNode 389))^3 ≤
        (45710634022352861005585488727934342724:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((38882145187307627788760446366843673/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 389) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 389) ≤
        (((38882153801549882892909903218786950/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_389_value]
  have hL := validLogNode_sound (221547480453427090204703854934648530805/100000000000000000000000000000000000:ℚ) 11 45710634022352861005585451152524450334 45710634022352861005585488727934342724
    FearlessGridWitness.S log_receipt_node_389
  have hE := exp_actual_node_389
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_390_value :
    gridNode 390 = (((225978430062495632008797932033341501421/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 390
       (certifiedNodeIntegers.getD 617 0) =
       225978430062495632008797932033341501421 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_390 :
    (46064065200538370353982735701658732216:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 390))^3 ∧
    (Real.log (gridNode 390))^3 ≤
        (46064065200538370353982773470506708405:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((38154452145151894993802500316344850/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 390) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 390) ≤
        (((38154460767236064852332037505185629/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_390_value]
  have hL := validLogNode_sound (225978430062495632008797932033341501421/100000000000000000000000000000000000:ℚ) 11 46064065200538370353982735701658732216 46064065200538370353982773470506708405
    FearlessGridWitness.S log_receipt_node_390
  have hE := exp_actual_node_390
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_391_value :
    gridNode 391 = (((230497998663745544648973890674008331449/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 391
       (certifiedNodeIntegers.getD 617 0) =
       230497998663745544648973890674008331449 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_391 :
    (46419313501611474904366370655556667249:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 391))^3 ∧
    (Real.log (gridNode 391))^3 ≤
        (46419313501611474904366408618339359215:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((37426233809860531386210645674218830/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 391) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 391) ≤
        (((37426242436533516295862613723924164/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_391_value]
  have hL := validLogNode_sound (230497998663745544648973890674008331449/100000000000000000000000000000000000:ℚ) 11 46419313501611474904366370655556667249 46419313501611474904366408618339359215
    FearlessGridWitness.S log_receipt_node_391
  have hE := exp_actual_node_391
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

#print axioms real_node_pair_384
#print axioms real_node_pair_385
#print axioms real_node_pair_386
#print axioms real_node_pair_387
#print axioms real_node_pair_388
#print axioms real_node_pair_389
#print axioms real_node_pair_390
#print axioms real_node_pair_391
end GPT6WitnessBridge
