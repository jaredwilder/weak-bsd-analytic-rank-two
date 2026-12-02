import GridOriginalIndex
import LogReceipt_067
import ExpReceipt_067
/-! Exact original E2605 signed heat-kernel endpoint data:
    block 67, nodes 536 through 543.
    True real log-cube + true exp(-C*t) on the ACTUAL gridNode i.
    All numeric data are checked against the original 617 rows.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem real_grid_node_536_value :
    gridNode 536 = (((4070915280339875745155771709180734797873/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 536
       (certifiedNodeIntegers.getD 617 0) =
       4070915280339875745155771709180734797873 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_536 :
    (119581173287777528346410993586016654940:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 536))^3 ∧
    (Real.log (gridNode 536))^3 ≤
        (119581173287777528346411090868058506899:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((2895320717042992527321590702/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 536) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 536) ≤
        (((2895332503672332190709162172/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_536_value]
  have hL := validLogNode_sound (4070915280339875745155771709180734797873/100000000000000000000000000000000000:ℚ) 15 119581173287777528346410993586016654940 119581173287777528346411090868058506899
    FearlessGridWitness.S log_receipt_node_536
  have hE := exp_actual_node_536
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_537_value :
    gridNode 537 = (((4152333585946673260058887143364349493830/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 537
       (certifiedNodeIntegers.getD 617 0) =
       4152333585946673260058887143364349493830 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_537 :
    (120251720365585132675303136766739479730:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 537))^3 ∧
    (Real.log (gridNode 537))^3 ≤
        (120251720365585132675303234412112638095:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((2046117696116568203086286152/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 537) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 537) ≤
        (((2046126192297438064123014603/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_537_value]
  have hL := validLogNode_sound (4152333585946673260058887143364349493830/100000000000000000000000000000000000:ℚ) 15 120251720365585132675303136766739479730 120251720365585132675303234412112638095
    FearlessGridWitness.S log_receipt_node_537
  have hE := exp_actual_node_537
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_538_value :
    gridNode 538 = (((4235380257665606725260064886231636483706/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 538
       (certifiedNodeIntegers.getD 617 0) =
       4235380257665606725260064886231636483706 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_538 :
    (120924769481830271936161100889412671008:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 538))^3 ∧
    (Real.log (gridNode 538))^3 ≤
        (120924769481830271936161198898794360269:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((1435982752552686843757033562/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 538) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 538) ≤
        (((1435988834498567021385847430/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_538_value]
  have hL := validLogNode_sound (4235380257665606725260064886231636483706/100000000000000000000000000000000000:ℚ) 15 120924769481830271936161100889412671008 120924769481830271936161198898794360269
    FearlessGridWitness.S log_receipt_node_538
  have hE := exp_actual_node_538
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_539_value :
    gridNode 539 = (((4320087862818918859765266183956269213380/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 539
       (certifiedNodeIntegers.getD 617 0) =
       4320087862818918859765266183956269213380 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_539 :
    (121600325295802401501297671467895863661:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 539))^3 ∧
    (Real.log (gridNode 539))^3 ≤
        (121600325295802401501297769841963309341:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((1000673060517254697974117818/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 539) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 539) ≤
        (((1000677383522135962163439327/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_539_value]
  have hL := validLogNode_sound (4320087862818918859765266183956269213380/100000000000000000000000000000000000:ℚ) 15 121600325295802401501297671467895863661 121600325295802401501297769841963309341
    FearlessGridWitness.S log_receipt_node_539
  have hE := exp_actual_node_539
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_540_value :
    gridNode 540 = (((4406489620075297236960571507635394597647/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 540
       (certifiedNodeIntegers.getD 617 0) =
       4406489620075297236960571507635394597647 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_540 :
    (122278392466790976743025634016048693610:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 540))^3 ∧
    (Real.log (gridNode 540))^3 ≤
        (122278392466790976743025732755479121211:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((692305931108344169971662318/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 540) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 540) ≤
        (((692308981753964829648811782/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_540_value]
  have hL := validLogNode_sound (4406489620075297236960571507635394597647/100000000000000000000000000000000000:ℚ) 15 122278392466790976743025634016048693610 122278392466790976743025732755479121211
    FearlessGridWitness.S log_receipt_node_540
  have hE := exp_actual_node_540
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_541_value :
    gridNode 541 = (((4494619412476803181699782937788102489599/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 541
       (certifiedNodeIntegers.getD 617 0) =
       4494619412476803181699782937788102489599 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_541 :
    (122958975654085453033657774047730796756:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 541))^3 ∧
    (Real.log (gridNode 541))^3 ≤
        (122958975654085453033657873153201430775:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((475449082169767506111465663/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 541) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 541) ≤
        (((475451219137244294782202073/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_541_value]
  have hL := validLogNode_sound (4494619412476803181699782937788102489599/100000000000000000000000000000000000:ℚ) 15 122958975654085453033657774047730796756 122958975654085453033657873153201430775
    FearlessGridWitness.S log_receipt_node_541
  have hE := exp_actual_node_541
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_542_value :
    gridNode 542 = (((4584511800726339245333778596543864539390/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 542
       (certifiedNodeIntegers.getD 617 0) =
       4584511800726339245333778596543864539390 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_542 :
    (123642079516975285745506877076801807994:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 542))^3 ∧
    (Real.log (gridNode 542))^3 ≤
        (123642079516975285745506976548989873954:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((324075420800067817211842425/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 542) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 542) ≤
        (((324076906531064473518098983/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_542_value]
  have hL := validLogNode_sound (4584511800726339245333778596543864539390/100000000000000000000000000000000000:ℚ) 15 123642079516975285745506877076801807994 123642079516975285745506976548989873954
    FearlessGridWitness.S log_receipt_node_542
  have hE := exp_actual_node_542
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_543_value :
    gridNode 543 = (((4676202036740866030240454168474741830177/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 543
       (certifiedNodeIntegers.getD 617 0) =
       4676202036740866030240454168474741830177 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_543 :
    (124327708714749930250885728617121363244:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 543))^3 ∧
    (Real.log (gridNode 543))^3 ≤
        (124327708714749930250885828456704086310:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((219209320318399438117606519/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 543) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 543) ≤
        (((219210345387866297694409711/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_543_value]
  have hL := validLogNode_sound (4676202036740866030240454168474741830177/100000000000000000000000000000000000:ℚ) 15 124327708714749930250885728617121363244 124327708714749930250885828456704086310
    FearlessGridWitness.S log_receipt_node_543
  have hE := exp_actual_node_543
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

#print axioms real_node_pair_536
#print axioms real_node_pair_537
#print axioms real_node_pair_538
#print axioms real_node_pair_539
#print axioms real_node_pair_540
#print axioms real_node_pair_541
#print axioms real_node_pair_542
#print axioms real_node_pair_543
end GPT6WitnessBridge
