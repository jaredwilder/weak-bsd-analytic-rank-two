import GridOriginalIndex
import LogReceipt_069
import ExpReceipt_069
/-! Exact original E2605 signed heat-kernel endpoint data:
    block 69, nodes 552 through 559.
    True real log-cube + true exp(-C*t) on the ACTUAL gridNode i.
    All numeric data are checked against the original 617 rows.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem real_grid_node_552_value :
    gridNode 552 = (((5588494303485523488804495876637540469836/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 552
       (certifiedNodeIntegers.getD 617 0) =
       5588494303485523488804495876637540469836 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_552 :
    (130612780347298397939743685272982784681:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 552))^3 ∧
    (Real.log (gridNode 552))^3 ≤
        (130612780347298397939743788449631592362:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((4482548103124610102887297/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 552) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 552) ≤
        (((4482573153889147476870024/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_552_value]
  have hL := validLogNode_sound (5588494303485523488804495876637540469836/100000000000000000000000000000000000:ℚ) 15 130612780347298397939743685272982784681 130612780347298397939743788449631592362
    FearlessGridWitness.S log_receipt_node_552
  have hE := exp_actual_node_552
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_553_value :
    gridNode 553 = (((5700264189555233958580585794170291279232/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 553
       (certifiedNodeIntegers.getD 617 0) =
       5700264189555233958580585794170291279232 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_553 :
    (131323919154841205857623225187891784635:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 553))^3 ∧
    (Real.log (gridNode 553))^3 ≤
        (131323919154841205857623328738884002787:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((2783270765419919856762501/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 553) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 553) ≤
        (((2783286630843812326791217/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_553_value]
  have hL := validLogNode_sound (5700264189555233958580585794170291279232/100000000000000000000000000000000000:ℚ) 15 131323919154841205857623225187891784635 131323919154841205857623328738884002787
    FearlessGridWitness.S log_receipt_node_553
  have hE := exp_actual_node_553
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_554_value :
    gridNode 554 = (((5814269473346338637752197510053697104816/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 554
       (certifiedNodeIntegers.getD 617 0) =
       5814269473346338637752197510053697104816 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_554 :
    (132037634549452834664473154265785136177:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 554))^3 ∧
    (Real.log (gridNode 554))^3 ≤
        (132037634549452834664473258192520633275:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((1711774557598035402079774/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 554) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 554) ≤
        (((1711784510345524845184460/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_554_value]
  have hL := validLogNode_sound (5814269473346338637752197510053697104816/100000000000000000000000000000000000:ℚ) 15 132037634549452834664473154265785136177 132037634549452834664473258192520633275
    FearlessGridWitness.S log_receipt_node_554
  have hE := exp_actual_node_554
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_555_value :
    gridNode 555 = (((5930554862813265410507241460254771046912/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 555
       (certifiedNodeIntegers.getD 617 0) =
       5930554862813265410507241460254771046912 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_555 :
    (132753931190422739732606258017846171424:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 555))^3 ∧
    (Real.log (gridNode 555))^3 ≤
        (132753931190422739732606362324411116304:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((1042594665342208873224381/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 555) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 555) ≤
        (((1042600848525406197096922/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_555_value]
  have hL := validLogNode_sound (5930554862813265410507241460254771046912/100000000000000000000000000000000000:ℚ) 15 132753931190422739732606258017846171424 132753931190422739732606362324411116304
    FearlessGridWitness.S log_receipt_node_555
  have hE := exp_actual_node_555
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_556_value :
    gridNode 556 = (((6049165960069530718717386289459866467850/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 556
       (certifiedNodeIntegers.getD 617 0) =
       6049165960069530718717386289459866467850 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_556 :
    (133472813737040376434335321946209069397:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 556))^3 ∧
    (Real.log (gridNode 556))^3 ≤
        (133472813737040376434335426648462048067:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((628749725421404685650006/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 556) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 556) ≤
        (((628753528844344864568012/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_556_value]
  have hL := validLogNode_sound (6049165960069530718717386289459866467850/100000000000000000000000000000000000:ℚ) 15 133472813737040376434335321946209069397 133472813737040376434335426648462048067
    FearlessGridWitness.S log_receipt_node_556
  have hE := exp_actual_node_556
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_557_value :
    gridNode 557 = (((6170149279270921333091734015249063797207/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 557
       (certifiedNodeIntegers.getD 617 0) =
       6170149279270921333091734015249063797207 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_557 :
    (134194286848595200141973131516071548203:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 557))^3 ∧
    (Real.log (gridNode 557))^3 ≤
        (134194286848595200141973236678741594606:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((375359459068739980693127/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 557) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 557) ≤
        (((375361775099780942483345/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_557_value]
  have hL := validLogNode_sound (6170149279270921333091734015249063797207/100000000000000000000000000000000000:ℚ) 15 134194286848595200141973131516071548203 134194286848595200141973236678741594606
    FearlessGridWitness.S log_receipt_node_557
  have hE := exp_actual_node_557
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_558_value :
    gridNode 558 = (((6293552264856339759753568695554045073151/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 558
       (certifiedNodeIntegers.getD 617 0) =
       6293552264856339759753568695554045073151 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_558 :
    (134918355184376666227832472049375823107:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 558))^3 ∧
    (Real.log (gridNode 558))^3 ≤
        (134918355184376666227832577929987688373:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((221787115102193693594658/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 558) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 558) ≤
        (((221788510935386630928608/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_558_value]
  have hL := validLogNode_sound (6293552264856339759753568695554045073151/100000000000000000000000000000000000:ℚ) 15 134918355184376666227832472049375823107 134918355184376666227832577929987688373
    FearlessGridWitness.S log_receipt_node_558
  have hE := exp_actual_node_558
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_559_value :
    gridNode 559 = (((6419423310153466554948640069465125974614/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 559
       (certifiedNodeIntegers.getD 617 0) =
       6419423310153466554948640069465125974614 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_559 :
    (135645023403674230064226128338574000160:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 559))^3 ∧
    (Real.log (gridNode 559))^3 ≤
        (135645023403674230064226235919579310076:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((129674636152376504430768/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 559) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 559) ≤
        (((129675468591430443140836/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_559_value]
  have hL := validLogNode_sound (6419423310153466554948640069465125974614/100000000000000000000000000000000000:ℚ) 15 135645023403674230064226128338574000160 135645023403674230064226235919579310076
    FearlessGridWitness.S log_receipt_node_559
  have hE := exp_actual_node_559
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

#print axioms real_node_pair_552
#print axioms real_node_pair_553
#print axioms real_node_pair_554
#print axioms real_node_pair_555
#print axioms real_node_pair_556
#print axioms real_node_pair_557
#print axioms real_node_pair_558
#print axioms real_node_pair_559
end GPT6WitnessBridge
