import GridOriginalIndex
import LogReceipt_040
import ExpReceipt_040
/-! Exact original E2605 signed heat-kernel endpoint data:
    block 40, nodes 320 through 327.
    True real log-cube + true exp(-C*t) on the ACTUAL gridNode i.
    All numeric data are checked against the original 617 rows.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem real_grid_node_320_value :
    gridNode 320 = (((56500847711514657727166702849272381561/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 320
       (certifiedNodeIntegers.getD 617 0) =
       56500847711514657727166702849272381561 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_320 :
    (25445932812273324225953004719749408105:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 320))^3 ∧
    (Real.log (gridNode 320))^3 ≤
        (25445932812273324225953025524106765744:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((78591350237645489893671150230874190/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 320) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 320) ≤
        (((78591354678123526558575756277019669/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_320_value]
  have hL := validLogNode_sound (56500847711514657727166702849272381561/100000000000000000000000000000000000:ℚ) 9 25445932812273324225953004719749408105 25445932812273324225953025524106765744
    FearlessGridWitness.S log_receipt_node_320
  have hE := exp_actual_node_320
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_321_value :
    gridNode 321 = (((57630864665744950881710036906257829192/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 321
       (certifiedNodeIntegers.getD 617 0) =
       57630864665744950881710036906257829192 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_321 :
    (25685234695249488772669127340011064213:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 321))^3 ∧
    (Real.log (gridNode 321))^3 ≤
        (25685234695249488772669148274598822889:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((78213594464761616335477416009611615/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 321) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 321) ≤
        (((78213598972278823841668359263048625/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_321_value]
  have hL := validLogNode_sound (57630864665744950881710036906257829192/100000000000000000000000000000000000:ℚ) 9 25685234695249488772669127340011064213 25685234695249488772669148274598822889
    FearlessGridWitness.S log_receipt_node_321
  have hE := exp_actual_node_321
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_322_value :
    gridNode 322 = (((58783481959059849899344237644382985775/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 322
       (certifiedNodeIntegers.getD 617 0) =
       58783481959059849899344237644382985775 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_322 :
    (25926032210140827831789399908811377446:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 322))^3 ∧
    (Real.log (gridNode 322))^3 ≤
        (25926032210140827831789420974035872142:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((77830154065091028312919302793222180/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 322) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 322) ≤
        (((77830158640218620140010214042323344/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_322_value]
  have hL := validLogNode_sound (58783481959059849899344237644382985775/100000000000000000000000000000000000:ℚ) 9 25926032210140827831789399908811377446 25926032210140827831789420974035872142
    FearlessGridWitness.S log_receipt_node_322
  have hE := exp_actual_node_322
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_323_value :
    gridNode 323 = (((59959151598241046897331122397270645490/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 323
       (certifiedNodeIntegers.getD 617 0) =
       59959151598241046897331122397270645490 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_323 :
    (26168330016236796775626607940009983127:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 323))^3 ∧
    (Real.log (gridNode 323))^3 ≤
        (26168330016236796775626629136277549068:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((77440981372252539942383163420531395/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 323) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 323) ≤
        (((77440986015548221161867626608355687/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_323_value]
  have hL := validLogNode_sound (59959151598241046897331122397270645490/100000000000000000000000000000000000:ℚ) 9 26168330016236796775626607940009983127 26168330016236796775626629136277549068
    FearlessGridWitness.S log_receipt_node_323
  have hE := exp_actual_node_323
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_324_value :
    gridNode 324 = (((61158334630205867835277744845216058399/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 324
       (certifiedNodeIntegers.getD 617 0) =
       61158334630205867835277744845216058399 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_324 :
    (26412132772826850976493536947466516955:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 324))^3 ∧
    (Real.log (gridNode 324))^3 ≤
        (26412132772826850976493558275183489372:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((77046029900116806713982079522120329/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 324) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 324) ≤
        (((77046034612123829363422186842624548/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_324_value]
  have hL := validLogNode_sound (61158334630205867835277744845216058399/100000000000000000000000000000000000:ℚ) 9 26412132772826850976493536947466516955 26412132772826850976493558275183489372
    FearlessGridWitness.S log_receipt_node_324
  have hE := exp_actual_node_324
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_325_value :
    gridNode 325 = (((62381501322809985191983299742120379566/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 325
       (certifiedNodeIntegers.getD 617 0) =
       62381501322809985191983299742120379566 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_325 :
    (26657445139200445806702972445040614616:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 325))^3 ∧
    (Real.log (gridNode 325))^3 ≤
        (26657445139200445806702993904613328365:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((76645254423792421717441326485934253/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 325) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 325) ≤
        (((76645259205038611073012343708469530/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_325_value]
  have hL := validLogNode_sound (62381501322809985191983299742120379566/100000000000000000000000000000000000:ℚ) 9 26657445139200445806702972445040614616 26657445139200445806702993904613328365
    FearlessGridWitness.S log_receipt_node_325
  have hE := exp_actual_node_325
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_326_value :
    gridNode 326 = (((63629131349266184895822965736962787157/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 326
       (certifiedNodeIntegers.getD 617 0) =
       63629131349266184895822965736962787157 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_326 :
    (26904271774647036638567699946591911453:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 326))^3 ∧
    (Real.log (gridNode 326))^3 ≤
        (26904271774647036638567721538426701762:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((76238611063077796076951778090316026/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 326) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 326) ≤
        (((76238615914074547627500058584061074/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_326_value]
  have hL := validLogNode_sound (63629131349266184895822965736962787157/100000000000000000000000000000000000:ℚ) 9 26904271774647036638567699946591911453 26904271774647036638567721538426701762
    FearlessGridWitness.S log_receipt_node_326
  have hE := exp_actual_node_326
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_327_value :
    gridNode 327 = (((64901713976251508593739425051702042900/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 327
       (certifiedNodeIntegers.getD 617 0) =
       64901713976251508593739425051702042900 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_327 :
    (27152617338456078844400504965980043143:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 327))^3 ∧
    (Real.log (gridNode 327))^3 ≤
        (27152617338456078844400526690483245244:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((75826057368393650813749040071325367/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 327) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 327) ≤
        (((75826062289634897782566114816936167/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_327_value]
  have hL := validLogNode_sound (64901713976251508593739425051702042900/100000000000000000000000000000000000:ℚ) 9 27152617338456078844400504965980043143 27152617338456078844400526690483245244
    FearlessGridWitness.S log_receipt_node_327
  have hE := exp_actual_node_327
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

#print axioms real_node_pair_320
#print axioms real_node_pair_321
#print axioms real_node_pair_322
#print axioms real_node_pair_323
#print axioms real_node_pair_324
#print axioms real_node_pair_325
#print axioms real_node_pair_326
#print axioms real_node_pair_327
end GPT6WitnessBridge
