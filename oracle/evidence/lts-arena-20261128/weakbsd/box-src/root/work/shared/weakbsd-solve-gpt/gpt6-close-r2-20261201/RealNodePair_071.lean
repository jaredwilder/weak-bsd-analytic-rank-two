import GridOriginalIndex
import LogReceipt_071
import ExpReceipt_071
/-! Exact original E2605 signed heat-kernel endpoint data:
    block 71, nodes 568 through 575.
    True real log-cube + true exp(-C*t) on the ACTUAL gridNode i.
    All numeric data are checked against the original 617 rows.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem real_grid_node_568_value :
    gridNode 568 = (((7671805092805243993911346000496362102228/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 568
       (certifiedNodeIntegers.getD 617 0) =
       7671805092805243993911346000496362102228 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_568 :
    (142302800918336839797422904072719823288:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 568))^3 ∧
    (Real.log (gridNode 568))^3 ≤
        (142302800918336839797423020600236977979:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((621958480544738331231/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 568) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 568) ≤
        (((621963252107280113268/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_568_value]
  have hL := validLogNode_sound (7671805092805243993911346000496362102228/100000000000000000000000000000000000:ℚ) 16 142302800918336839797422904072719823288 142302800918336839797423020600236977979
    FearlessGridWitness.S log_receipt_node_568
  have hE := exp_actual_node_568
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_569_value :
    gridNode 569 = (((7825241194661348873789572920506289344272/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 569
       (certifiedNodeIntegers.getD 617 0) =
       7825241194661348873789572920506289344272 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_569 :
    (143055724233715426616362932244691421353:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 569))^3 ∧
    (Real.log (gridNode 569))^3 ≤
        (143055724233715426616363049182877921800:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((323323016354065282544/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 569) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 569) ≤
        (((323325546444551309780/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_569_value]
  have hL := validLogNode_sound (7825241194661348873789572920506289344272/100000000000000000000000000000000000:ℚ) 16 143055724233715426616362932244691421353 143055724233715426616363049182877921800
    FearlessGridWitness.S log_receipt_node_569
  have hE := exp_actual_node_569
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_570_value :
    gridNode 570 = (((7981746018554575851265364378916415131157/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 570
       (certifiedNodeIntegers.getD 617 0) =
       7981746018554575851265364378916415131157 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_570 :
    (143811298684794120281277917802076795167:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 570))^3 ∧
    (Real.log (gridNode 570))^3 ≤
        (143811298684794120281278035151655014900:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((165893493994974249162/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 570) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 570) ≤
        (((165894818119993855428/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_570_value]
  have hL := validLogNode_sound (7981746018554575851265364378916415131157/100000000000000000000000000000000000:ℚ) 16 143811298684794120281277917802076795167 143811298684794120281278035151655014900
    FearlessGridWitness.S log_receipt_node_570
  have hE := exp_actual_node_570
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_571_value :
    gridNode 571 = (((8141380938925667368290671666494743433780/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 571
       (certifiedNodeIntegers.getD 617 0) =
       8141380938925667368290671666494743433780 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_571 :
    (144569528930862376164480646258735579564:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 571))^3 ∧
    (Real.log (gridNode 571))^3 ≤
        (144569528930862376164480764020427892090:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((83989682841443228418/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 571) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 571) ≤
        (((83990366636229693300/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_571_value]
  have hL := validLogNode_sound (8141380938925667368290671666494743433780/100000000000000000000000000000000000:ℚ) 16 144569528930862376164480646258735579564 144569528930862376164480764020427892090
    FearlessGridWitness.S log_receipt_node_571
  have hE := exp_actual_node_571
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_572_value :
    gridNode 572 = (((8304208557704180715656485099824638302455/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 572
       (certifiedNodeIntegers.getD 617 0) =
       8304208557704180715656485099824638302455 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_572 :
    (145330419631209649638283903128527410478:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 572))^3 ∧
    (Real.log (gridNode 572))^3 ≤
        (145330419631209649638284021303056189318:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((41947922805402515111/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 572) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 572) ≤
        (((41948271151148419510/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_572_value]
  have hL := validLogNode_sound (8304208557704180715656485099824638302455/100000000000000000000000000000000000:ℚ) 16 145330419631209649638283903128527410478 145330419631209649638284021303056189318
    FearlessGridWitness.S log_receipt_node_572
  have hE := exp_actual_node_572
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_573_value :
    gridNode 573 = (((8470292728858264329969614801821131068504/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 573
       (certifiedNodeIntegers.getD 617 0) =
       8470292728858264329969614801821131068504 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_573 :
    (146093975445125396075000473925311923873:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 573))^3 ∧
    (Real.log (gridNode 573))^3 ≤
        (146093975445125396075000592513399542546:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((20661634244404632771/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 573) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 573) ≤
        (((20661809255236134921/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_573_value]
  have hL := validLogNode_sound (8470292728858264329969614801821131068504/100000000000000000000000000000000000:ℚ) 16 146093975445125396075000473925311923873 146093975445125396075000592513399542546
    FearlessGridWitness.S log_receipt_node_573
  have hE := exp_actual_node_573
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_574_value :
    gridNode 574 = (((8639698583435429616569007097857553689874/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 574
       (certifiedNodeIntegers.getD 617 0) =
       8639698583435429616569007097857553689874 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_574 :
    (146860201031899070846943144162948754554:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 574))^3 ∧
    (Real.log (gridNode 574))^3 ≤
        (146860201031899070846943263165317586568:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((10033858280688466867/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 574) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 574) ≤
        (((10033944970574127626/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_574_value]
  have hL := validLogNode_sound (8639698583435429616569007097857553689874/100000000000000000000000000000000000:ℚ) 16 146860201031899070846943144162948754554 146860201031899070846943263165317586568
    FearlessGridWitness.S log_receipt_node_574
  have hE := exp_actual_node_574
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_575_value :
    gridNode 575 = (((8812492555104138208900387239814704763671/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 575
       (certifiedNodeIntegers.getD 617 0) =
       8812492555104138208900387239814704763671 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_575 :
    (147629101050820129326424699355297538471:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 575))^3 ∧
    (Real.log (gridNode 575))^3 ≤
        (147629101050820129326424818772669957368:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((4802831186127801465/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 575) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 575) ≤
        (((4802873511228367182/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_575_value]
  have hL := validLogNode_sound (8812492555104138208900387239814704763671/100000000000000000000000000000000000:ℚ) 16 147629101050820129326424699355297538471 147629101050820129326424818772669957368
    FearlessGridWitness.S log_receipt_node_575
  have hE := exp_actual_node_575
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

#print axioms real_node_pair_568
#print axioms real_node_pair_569
#print axioms real_node_pair_570
#print axioms real_node_pair_571
#print axioms real_node_pair_572
#print axioms real_node_pair_573
#print axioms real_node_pair_574
#print axioms real_node_pair_575
end GPT6WitnessBridge
