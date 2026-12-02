import GridOriginalIndex
import LogReceipt_045
import ExpReceipt_045
/-! Exact original E2605 signed heat-kernel endpoint data:
    block 45, nodes 360 through 367.
    True real log-cube + true exp(-C*t) on the ACTUAL gridNode i.
    All numeric data are checked against the original 617 rows.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem real_grid_node_360_value :
    gridNode 360 = (((124756112774886816461943057750442000489/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 360
       (certifiedNodeIntegers.getD 617 0) =
       124756112774886816461943057750442000489 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_360 :
    (36230634804975104220155743412162574963:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 360))^3 ∧
    (Real.log (gridNode 360))^3 ≤
        (36230634804975104220155772668290109129:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((58746676036061654072934957175048393/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 360) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 360) ≤
        (((58746683365069051946810705698678686/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_360_value]
  have hL := validLogNode_sound (124756112774886816461943057750442000489/100000000000000000000000000000000000:ℚ) 10 36230634804975104220155743412162574963 36230634804975104220155772668290109129
    FearlessGridWitness.S log_receipt_node_360
  have hE := exp_actual_node_360
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_361_value :
    gridNode 361 = (((127251235030384552791181918905450840498/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 361
       (certifiedNodeIntegers.getD 617 0) =
       127251235030384552791181918905450840498 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_361 :
    (36533396210333439667010564768289321085:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 361))^3 ∧
    (Real.log (gridNode 361))^3 ≤
        (36533396210333439667010594187176638671:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((58124999834522612871108779345070229/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 361) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 361) ≤
        (((58125007231001098560510137547054601/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_361_value]
  have hL := validLogNode_sound (127251235030384552791181918905450840498/100000000000000000000000000000000000:ℚ) 10 36533396210333439667010564768289321085 36533396210333439667010594187176638671
    FearlessGridWitness.S log_receipt_node_361
  have hE := exp_actual_node_361
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_362_value :
    gridNode 362 = (((129796259730992243847005557283559857307/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 362
       (certifiedNodeIntegers.getD 617 0) =
       129796259730992243847005557283559857307 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_362 :
    (36837839619185164518780956627295217861:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 362))^3 ∧
    (Real.log (gridNode 362))^3 ≤
        (36837839619185164518780986209393802633:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((57497667085954982353601611780634171/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 362) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 362) ≤
        (((57497674548937597701942920187420339/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_362_value]
  have hL := validLogNode_sound (129796259730992243847005557283559857307/100000000000000000000000000000000000:ℚ) 10 36837839619185164518780956627295217861 36837839619185164518780986209393802633
    FearlessGridWitness.S log_receipt_node_362
  have hE := exp_actual_node_362
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_363_value :
    gridNode 363 = (((132392184925612088723945668429231054453/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 363
       (certifiedNodeIntegers.getD 617 0) =
       132392184925612088723945668429231054453 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_363 :
    (37143969690819734147779704503039901026:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 363))^3 ∧
    (Real.log (gridNode 363))^3 ≤
        (37143969690819734147779734248801236284:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((56864762344438288934248271933858899/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 363) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 363) ≤
        (((56864769872888919344108081507054945/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_363_value]
  have hL := validLogNode_sound (132392184925612088723945668429231054453/100000000000000000000000000000000000:ℚ) 10 37143969690819734147779704503039901026 37143969690819734147779734248801236284
    FearlessGridWitness.S log_receipt_node_363
  have hE := exp_actual_node_363
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_364_value :
    gridNode 364 = (((135040028624124330498424581797815675542/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 364
       (certifiedNodeIntegers.getD 617 0) =
       135040028624124330498424581797815675542 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_364 :
    (37451791084526603926319593909383006308:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 364))^3 ∧
    (Real.log (gridNode 364))^3 ≤
        (37451791084526603926319623819258575333:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((56226376063837313024169071694784067/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 364) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 364) ≤
        (((56226383656649258782298635081355948/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_364_value]
  have hL := validLogNode_sound (135040028624124330498424581797815675542/100000000000000000000000000000000000:ℚ) 10 37451791084526603926319593909383006308 37451791084526603926319623819258575333
    FearlessGridWitness.S log_receipt_node_364
  have hE := exp_actual_node_364
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_365_value :
    gridNode 365 = (((137740829196606817108393073433771989052/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 365
       (certifiedNodeIntegers.getD 617 0) =
       137740829196606817108393073433771989052 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_365 :
    (37761308459595229226713410360184168960:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 365))^3 ∧
    (Real.log (gridNode 365))^3 ≤
        (37761308459595229226713440434625455367:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((55582604716683558213134818405971812/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 365) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 365) ≤
        (((55582612372678148067866718487843685/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_365_value]
  have hL := validLogNode_sound (137740829196606817108393073433771989052/100000000000000000000000000000000000:ℚ) 10 37761308459595229226713410360184168960 37761308459595229226713440434625455367
    FearlessGridWitness.S log_receipt_node_365
  have hE := exp_actual_node_365
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_366_value :
    gridNode 366 = (((140495645780538953450560934902447428833/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 366
       (certifiedNodeIntegers.getD 617 0) =
       140495645780538953450560934902447428833 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_366 :
    (38072526475315065421273939369303024719:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 366))^3 ∧
    (Real.log (gridNode 366))^3 ≤
        (38072526475315065421273969608761512114:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((54933550909271420275741782721374163/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 366) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 366) ≤
        (((54933558627196672459376290847049707/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_366_value]
  have hL := validLogNode_sound (140495645780538953450560934902447428833/100000000000000000000000000000000000:ℚ) 10 38072526475315065421273939369303024719 38072526475315065421273969608761512114
    FearlessGridWitness.S log_receipt_node_366
  have hE := exp_actual_node_366
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_367_value :
    gridNode 367 = (((143305558696149732519572153600496377409/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 367
       (certifiedNodeIntegers.getD 617 0) =
       143305558696149732519572153600496377409 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_367 :
    (38385449790975567882313966450599209315:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 367))^3 ∧
    (Real.log (gridNode 367))^3 ≤
        (38385449790975567882313996855526380831:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((54279323492521770598286441290383833/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 367) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 367) ≤
        (((54279331271051106696396994683649619/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_367_value]
  have hL := validLogNode_sound (143305558696149732519572153600496377409/100000000000000000000000000000000000:ℚ) 10 38385449790975567882313966450599209315 38385449790975567882313996855526380831
    FearlessGridWitness.S log_receipt_node_367
  have hE := exp_actual_node_367
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

#print axioms real_node_pair_360
#print axioms real_node_pair_361
#print axioms real_node_pair_362
#print axioms real_node_pair_363
#print axioms real_node_pair_364
#print axioms real_node_pair_365
#print axioms real_node_pair_366
#print axioms real_node_pair_367
end GPT6WitnessBridge
