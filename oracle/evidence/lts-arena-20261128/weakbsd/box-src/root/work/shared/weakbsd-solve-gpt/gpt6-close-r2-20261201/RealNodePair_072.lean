import GridOriginalIndex
import LogReceipt_072
import ExpReceipt_072
/-! Exact original E2605 signed heat-kernel endpoint data:
    block 72, nodes 576 through 583.
    True real log-cube + true exp(-C*t) on the ACTUAL gridNode i.
    All numeric data are checked against the original 617 rows.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem real_grid_node_576_value :
    gridNode 576 = (((8988742406206220973078394984610998858944/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 576
       (certifiedNodeIntegers.getD 617 0) =
       8988742406206220973078394984610998858944 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_576 :
    (148400680161178026885757925016217911209:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 576))^3 ∧
    (Real.log (gridNode 576))^3 ≤
        (148400680161178026885758044849316290877:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((2265308050554593640/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 576) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 576) ≤
        (((2265328412916646658/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_576_value]
  have hL := validLogNode_sound (8988742406206220973078394984610998858944/100000000000000000000000000000000000:ℚ) 16 148400680161178026885757925016217911209 148400680161178026885758044849316290877
    FearlessGridWitness.S log_receipt_node_576
  have hE := exp_actual_node_576
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_577_value :
    gridNode 577 = (((9168517254330345392539962884303218836122/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 577
       (certifiedNodeIntegers.getD 617 0) =
       9168517254330345392539962884303218836122 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_577 :
    (149174943022262218897255606659569508720:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 577))^3 ∧
    (Real.log (gridNode 577))^3 ≤
        (149174943022262218897255726909116221907:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((1052518683347644752/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 577) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 577) ≤
        (((1052528333427591926/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_577_value]
  have hL := validLogNode_sound (9168517254330345392539962884303218836122/100000000000000000000000000000000000:ℚ) 16 149174943022262218897255606659569508720 149174943022262218897255726909116221907
    FearlessGridWitness.S log_receipt_node_577
  have hE := exp_actual_node_577
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_578_value :
    gridNode 578 = (((9351887599416952300390762141989283212844/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 578
       (certifiedNodeIntegers.getD 617 0) =
       9351887599416952300390762141989283212844 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_578 :
    (149951894293362160733230529799211965794:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 578))^3 ∧
    (Real.log (gridNode 578))^3 ≤
        (149951894293362160733230650465929386410:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((481586617457159031/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 578) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 578) ≤
        (((481591121222134194/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_578_value]
  have hL := validLogNode_sound (9351887599416952300390762141989283212844/100000000000000000000000000000000000:ℚ) 16 149951894293362160733230529799211965794 149951894293362160733230650465929386410
    FearlessGridWitness.S log_receipt_node_578
  have hE := exp_actual_node_578
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_579_value :
    gridNode 579 = (((9538925351405291346398577384829068877100/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 579
       (certifiedNodeIntegers.getD 617 0) =
       9538925351405291346398577384829068877100 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_579 :
    (150731538633767307765995479949004918405:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 579))^3 ∧
    (Real.log (gridNode 579))^3 ≤
        (150731538633767307765995601033615420365:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((216934136895121480/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 579) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 579) ≤
        (((216936206223529064/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_579_value]
  have hL := validLogNode_sound (9538925351405291346398577384829068877100/100000000000000000000000000000000000:ℚ) 16 150731538633767307765995479949004918405 150731538633767307765995601033615420365
    FearlessGridWitness.S log_receipt_node_579
  have hE := exp_actual_node_579
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_580_value :
    gridNode 580 = (((9729703858433397173326548932525650254642/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 580
       (certifiedNodeIntegers.getD 617 0) =
       9729703858433397173326548932525650254642 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_580 :
    (151513880702767115367863242622808002511:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 580))^3 ∧
    (Real.log (gridNode 580))^3 ≤
        (151513880702767115367863364126033958544:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((96173286257440580/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 580) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 580) ≤
        (((96174221999587197/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_580_value]
  have hL := validLogNode_sound (9729703858433397173326548932525650254642/100000000000000000000000000000000000:ℚ) 16 151513880702767115367863242622808002511 151513880702767115367863364126033958544
    FearlessGridWitness.S log_receipt_node_580
  have hE := exp_actual_node_580
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_581_value :
    gridNode 581 = (((9924297935602065116793079911176163259734/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 581
       (certifiedNodeIntegers.getD 617 0) =
       9924297935602065116793079911176163259734 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_581 :
    (152298925159651038911146603334480852508:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 581))^3 ∧
    (Real.log (gridNode 581))^3 ≤
        (152298925159651038911146725257044636926:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((41948413982531080/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 581) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 581) ≤
        (((41948830293155161/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_581_value]
  have hL := validLogNode_sound (9924297935602065116793079911176163259734/100000000000000000000000000000000000:ℚ) 16 152298925159651038911146603334480852508 152298925159651038911146725257044636926
    FearlessGridWitness.S log_receipt_node_581
  have hE := exp_actual_node_581
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_582_value :
    gridNode 582 = (((10122783894314106419128941509399686524928/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 582
       (certifiedNodeIntegers.getD 617 0) =
       10122783894314106419128941509399686524928 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_582 :
    (153086676663708533768158347597883103145:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 582))^3 ∧
    (Real.log (gridNode 582))^3 ≤
        (153086676663708533768158469940507091470:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((17995746063653493/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 582) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 582) ≤
        (((17995928231623935/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_582_value]
  have hL := validLogNode_sound (10122783894314106419128941509399686524928/100000000000000000000000000000000000:ℚ) 16 153086676663708533768158347597883103145 153086676663708533768158469940507091470
    FearlessGridWitness.S log_receipt_node_582
  have hE := exp_actual_node_582
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_583_value :
    gridNode 583 = (((10325239572200388547511520339587680255426/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 583
       (certifiedNodeIntegers.getD 617 0) =
       10325239572200388547511520339587680255426 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_583 :
    (153877139874229055311211260926874374006:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 583))^3 ∧
    (Real.log (gridNode 583))^3 ≤
        (153877139874229055311211383690280956952:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((7590550139850766/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 583) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 583) ≤
        (((7590628514504064/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_583_value]
  have hL := validLogNode_sound (10325239572200388547511520339587680255426/100000000000000000000000000000000000:ℚ) 16 153877139874229055311211260926874374006 153877139874229055311211383690280956952
    FearlessGridWitness.S log_receipt_node_583
  have hE := exp_actual_node_583
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

#print axioms real_node_pair_576
#print axioms real_node_pair_577
#print axioms real_node_pair_578
#print axioms real_node_pair_579
#print axioms real_node_pair_580
#print axioms real_node_pair_581
#print axioms real_node_pair_582
#print axioms real_node_pair_583
end GPT6WitnessBridge
