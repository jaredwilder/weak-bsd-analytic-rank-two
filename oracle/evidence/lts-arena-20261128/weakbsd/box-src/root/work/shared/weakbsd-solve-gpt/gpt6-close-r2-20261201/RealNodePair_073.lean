import GridOriginalIndex
import LogReceipt_073
import ExpReceipt_073
/-! Exact original E2605 signed heat-kernel endpoint data:
    block 73, nodes 584 through 591.
    True real log-cube + true exp(-C*t) on the ACTUAL gridNode i.
    All numeric data are checked against the original 617 rows.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem real_grid_node_584_value :
    gridNode 584 = (((10531744363644396318461750746379433860534/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 584
       (certifiedNodeIntegers.getD 617 0) =
       10531744363644396318461750746379433860534 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_584 :
    (154670319450502058912618128835314192942:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 584))^3 ∧
    (Real.log (gridNode 584))^3 ≤
        (154670319450502058912618252020225869755:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((3146869393128725/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 584) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 584) ≤
        (((3146902535327243/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_584_value]
  have hL := validLogNode_sound (10531744363644396318461750746379433860534/100000000000000000000000000000000000:ℚ) 16 154670319450502058912618128835314192942 154670319450502058912618252020225869755
    FearlessGridWitness.S log_receipt_node_584
  have hE := exp_actual_node_584
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_585_value :
    gridNode 585 = (((10742379250917284244830985761307022537744/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 585
       (certifiedNodeIntegers.getD 617 0) =
       10742379250917284244830985761307022537744 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_585 :
    (155466220051816999944691736837061474774:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 585))^3 ∧
    (Real.log (gridNode 585))^3 ≤
        (155466220051816999944691860444201467055:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((1281847299568012/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 585) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 585) ≤
        (((1281861069731809/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_585_value]
  have hL := validLogNode_sound (10742379250917284244830985761307022537744/100000000000000000000000000000000000:ℚ) 16 155466220051816999944691736837061474774 155466220051816999944691860444201467055
    FearlessGridWitness.S log_receipt_node_585
  have hE := exp_actual_node_585
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_586_value :
    gridNode 586 = (((10957226835935629929727605476533162988498/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 586
       (certifiedNodeIntegers.getD 617 0) =
       10957226835935629929727605476533162988498 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_586 :
    (156264846337463333779744870445971452711:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 586))^3 ∧
    (Real.log (gridNode 586))^3 ≤
        (156264846337463333779744994476067396970:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((512853139749083/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 586) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 586) ≤
        (((512858759228057/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_586_value]
  have hL := validLogNode_sound (10957226835935629929727605476533162988498/100000000000000000000000000000000000:ℚ) 16 156264846337463333779744870445971452711 156264846337463333779744994476067396970
    FearlessGridWitness.S log_receipt_node_586
  have hE := exp_actual_node_586
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_587_value :
    gridNode 587 = (((11176371372654342528322157586063826248267/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 587
       (certifiedNodeIntegers.getD 617 0) =
       11176371372654342528322157586063826248267 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_587 :
    (157066202966730515790090315175878841643:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 587))^3 ∧
    (Real.log (gridNode 587))^3 ≤
        (157066202966730515790090439629683369014:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((201461878449888/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 587) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 587) ≤
        (((201464130075243/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_587_value]
  have hL := validLogNode_sound (11176371372654342528322157586063826248267/100000000000000000000000000000000000:ℚ) 16 157066202966730515790090315175878841643 157066202966730515790090439629683369014
    FearlessGridWitness.S log_receipt_node_587
  have hE := exp_actual_node_587
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_588_value :
    gridNode 588 = (((11399898800107429378888600737785102773232/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 588
       (certifiedNodeIntegers.getD 617 0) =
       11399898800107429378888600737785102773232 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_588 :
    (157870294598908001348040856540511851941:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 588))^3 ∧
    (Real.log (gridNode 588))^3 ≤
        (157870294598908001348040981418909443066:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((77674190637760/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 588) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 588) ≤
        (((77675076120721/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_588_value]
  have hL := validLogNode_sound (11399898800107429378888600737785102773232/100000000000000000000000000000000000:ℚ) 16 157870294598908001348040856540511851941 157870294598908001348040981418909443066
    FearlessGridWitness.S log_receipt_node_588
  have hE := exp_actual_node_588
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_589_value :
    gridNode 589 = (((11627896776109577966466372752540804828696/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 589
       (certifiedNodeIntegers.getD 617 0) =
       11627896776109577966466372752540804828696 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_589 :
    (158677125893285245825909280053081316092:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 589))^3 ∧
    (Real.log (gridNode 589))^3 ≤
        (158677125893285245825909405357607509530:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((29382062035800/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 589) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 589) ≤
        (((29382403689372/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_589_value]
  have hL := validLogNode_sound (11627896776109577966466372752540804828696/100000000000000000000000000000000000:ℚ) 16 158677125893285245825909280053081316092 158677125893285245825909405357607509530
    FearlessGridWitness.S log_receipt_node_589
  have hE := exp_actual_node_589
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_590_value :
    gridNode 590 = (((11860454711631769525795700207591620925269/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 590
       (certifiedNodeIntegers.getD 617 0) =
       11860454711631769525795700207591620925269 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_590 :
    (159486701509151704596008371224435533813:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 590))^3 ∧
    (Real.log (gridNode 590))^3 ≤
        (159486701509151704596008496959648450065:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((10900437189821/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 590) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 590) ≤
        (((10900566474730/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_590_value]
  have hL := validLogNode_sound (11860454711631769525795700207591620925269/100000000000000000000000000000000000:ℚ) 16 159486701509151704596008371224435533813 159486701509151704596008496959648450065
    FearlessGridWitness.S log_receipt_node_590
  have hE := exp_actual_node_590
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_591_value :
    gridNode 591 = (((12097663805864404916311614211743453343774/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 591
       (certifiedNodeIntegers.getD 617 0) =
       12097663805864404916311614211743453343774 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_591 :
    (160299026105796833030650915555241759191:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 591))^3 ∧
    (Real.log (gridNode 591))^3 ≤
        (160299026105796833030651041738944725277:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((3964539918881/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 591) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 591) ≤
        (((3964587880843/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_591_value]
  have hL := validLogNode_sound (12097663805864404916311614211743453343774/100000000000000000000000000000000000:ℚ) 16 160299026105796833030650915555241759191 160299026105796833030651041738944725277
    FearlessGridWitness.S log_receipt_node_591
  have hE := exp_actual_node_591
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

#print axioms real_node_pair_584
#print axioms real_node_pair_585
#print axioms real_node_pair_586
#print axioms real_node_pair_587
#print axioms real_node_pair_588
#print axioms real_node_pair_589
#print axioms real_node_pair_590
#print axioms real_node_pair_591
end GPT6WitnessBridge
