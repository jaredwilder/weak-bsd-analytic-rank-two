import GridOriginalIndex
import LogReceipt_044
import ExpReceipt_044
/-! Exact original E2605 signed heat-kernel endpoint data:
    block 44, nodes 352 through 359.
    True real log-cube + true exp(-C*t) on the ACTUAL gridNode i.
    All numeric data are checked against the original 617 rows.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem real_grid_node_352_value :
    gridNode 352 = (((106478141000473566460261529573559256103/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 352
       (certifiedNodeIntegers.getD 617 0) =
       106478141000473566460261529573559256103 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_352 :
    (33868536573135794544743449003641767539:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 352))^3 ∧
    (Real.log (gridNode 352))^3 ≤
        (33868536573135794544743476973944437089:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((63508151165887143494951964571110400/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 352) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 352) ≤
        (((63508157928117378030518756378947299/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_352_value]
  have hL := validLogNode_sound (106478141000473566460261529573559256103/100000000000000000000000000000000000:ℚ) 10 33868536573135794544743449003641767539 33868536573135794544743476973944437089
    FearlessGridWitness.S log_receipt_node_352
  have hE := exp_actual_node_352
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_353_value :
    gridNode 353 = (((108607703820483037789466760165030441225/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 353
       (certifiedNodeIntegers.getD 617 0) =
       108607703820483037789466760165030441225 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_353 :
    (34158009684967408155533984835682187607:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 353))^3 ∧
    (Real.log (gridNode 353))^3 ≤
        (34158009684967408155534012965132773284:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((62934104835543174900560278271523266/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 353) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 353) ≤
        (((62934111670672164260288484442378065/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_353_value]
  have hL := validLogNode_sound (108607703820483037789466760165030441225/100000000000000000000000000000000000:ℚ) 10 34158009684967408155533984835682187607 34158009684967408155534012965132773284
    FearlessGridWitness.S log_receipt_node_353
  have hE := exp_actual_node_353
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_354_value :
    gridNode 354 = (((110779857896892698545256095368331050049/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 354
       (certifiedNodeIntegers.getD 617 0) =
       110779857896892698545256095368331050049 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_354 :
    (34449127525976768192737807059724674052:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 354))^3 ∧
    (Real.log (gridNode 354))^3 ≤
        (34449127525976768192737835348774659021:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((62353922726612179068227328868737278/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 354) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 354) ≤
        (((62353929634171260645352311178937955/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_354_value]
  have hL := validLogNode_sound (110779857896892698545256095368331050049/100000000000000000000000000000000000:ℚ) 10 34449127525976768192737807059724674052 34449127525976768192737835348774659021
    FearlessGridWitness.S log_receipt_node_354
  have hE := exp_actual_node_354
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_355_value :
    gridNode 355 = (((112995455054830552516161217275697671049/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 355
       (certifiedNodeIntegers.getD 617 0) =
       112995455054830552516161217275697671049 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_355 :
    (34741894755453330028667701189628862161:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 355))^3 ∧
    (Real.log (gridNode 355))^3 ≤
        (34741894755453330028667729638729730009:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((61767646795339021699119164691143786/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 355) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 355) ≤
        (((61767653774802773328331903134741180/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_355_value]
  have hL := validLogNode_sound (112995455054830552516161217275697671049/100000000000000000000000000000000000:ℚ) 10 34741894755453330028667701189628862161 34741894755453330028667729638729730009
    FearlessGridWitness.S log_receipt_node_355
  have hE := exp_actual_node_355
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_356_value :
    gridNode 356 = (((115255364155927163566484441621211624469/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 356
       (certifiedNodeIntegers.getD 617 0) =
       115255364155927163566484441621211624469 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_356 :
    (35036316032686549035636452739254387644:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 356))^3 ∧
    (Real.log (gridNode 356))^3 ≤
        (35036316032686549035636481348857621978:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((61175323858239754706696405094013491/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 356) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 356) ≤
        (((61175330909024389665266001043914875/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_356_value]
  have hL := validLogNode_sound (115255364155927163566484441621211624469/100000000000000000000000000000000000:ℚ) 10 35036316032686549035636452739254387644 35036316032686549035636481348857621978
    FearlessGridWitness.S log_receipt_node_356
  have hE := exp_actual_node_356
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_357_value :
    gridNode 357 = (((117560471439045706837814130453635856958/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 357
       (certifiedNodeIntegers.getD 617 0) =
       117560471439045706837814130453635856958 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_357 :
    (35332396016965880585956847222460886076:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 357))^3 ∧
    (Real.log (gridNode 357))^3 ≤
        (35332396016965880585956875993017970197:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((60577005727294384970217204781314870/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 357) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 357) ≤
        (((60577012848756155237910277273387684/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_357_value]
  have hL := validLogNode_sound (117560471439045706837814130453635856958/100000000000000000000000000000000000:ℚ) 10 35332396016965880585956847222460886076 35332396016965880585956875993017970197
    FearlessGridWitness.S log_receipt_node_357
  have hE := exp_actual_node_357
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_358_value :
    gridNode 358 = (((119911680867826620974570413062708574097/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 358
       (certifiedNodeIntegers.getD 617 0) =
       119911680867826620974570413062708574097 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_358 :
    (35630139367580780051941670153107993185:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 358))^3 ∧
    (Real.log (gridNode 358))^3 ≤
        (35630139367580780051941699085070410386:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((59972749344294689272196674611584632/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 358) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 358) ≤
        (((59972756535728300579857167953672847/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_358_value]
  have hL := validLogNode_sound (119911680867826620974570413062708574097/100000000000000000000000000000000000:ℚ) 10 35630139367580780051941670153107993185 35630139367580780051941699085070410386
    FearlessGridWitness.S log_receipt_node_358
  have hE := exp_actual_node_358
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_359_value :
    gridNode 359 = (((122309914485183153394061821323962745578/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 359
       (certifiedNodeIntegers.getD 617 0) =
       122309914485183153394061821323962745578 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_359 :
    (35929550743820702805903707045055344244:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 359))^3 ∧
    (Real.log (gridNode 359))^3 ≤
        (35929550743820702805903736138874578275:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((59362616914040602620774359746748908/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 359) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 359) ≤
        (((59362624174677645017706357218817998/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_359_value]
  have hL := validLogNode_sound (122309914485183153394061821323962745578/100000000000000000000000000000000000:ℚ) 10 35929550743820702805903707045055344244 35929550743820702805903736138874578275
    FearlessGridWitness.S log_receipt_node_359
  have hE := exp_actual_node_359
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

#print axioms real_node_pair_352
#print axioms real_node_pair_353
#print axioms real_node_pair_354
#print axioms real_node_pair_355
#print axioms real_node_pair_356
#print axioms real_node_pair_357
#print axioms real_node_pair_358
#print axioms real_node_pair_359
end GPT6WitnessBridge
