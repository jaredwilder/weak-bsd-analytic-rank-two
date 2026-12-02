import GridOriginalIndex
import LogReceipt_062
import ExpReceipt_062
/-! Exact original E2605 signed heat-kernel endpoint data:
    block 62, nodes 496 through 503.
    True real log-cube + true exp(-C*t) on the ACTUAL gridNode i.
    All numeric data are checked against the original 617 rows.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem real_grid_node_496_value :
    gridNode 496 = (((1843678511497049118123643922790553709474/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 496
       (certifiedNodeIntegers.getD 617 0) =
       1843678511497049118123643922790553709474 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_496 :
    (94757473051304325251920745174424958275:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 496))^3 ∧
    (Real.log (gridNode 496))^3 ≤
        (94757473051304325251920822924931593834:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((38545588317743612500990234553927/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 496) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 496) ≤
        (((38545659383482018103850069898400/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_496_value]
  have hL := validLogNode_sound (1843678511497049118123643922790553709474/100000000000000000000000000000000000:ℚ) 14 94757473051304325251920745174424958275 94757473051304325251920822924931593834
    FearlessGridWitness.S log_receipt_node_496
  have hE := exp_actual_node_496
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_497_value :
    gridNode 497 = (((1880552081726990100486116801246364783663/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 497
       (certifiedNodeIntegers.getD 617 0) =
       1880552081726990100486116801246364783663 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_497 :
    (95331759208963937598664172064341599751:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 497))^3 ∧
    (Real.log (gridNode 497))^3 ≤
        (95331759208963937598664250128674381115:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((32937768454656196302159331792978/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 497) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 497) ≤
        (((32937830395903472999956027602340/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_497_value]
  have hL := validLogNode_sound (1880552081726990100486116801246364783663/100000000000000000000000000000000000:ℚ) 14 95331759208963937598664172064341599751 95331759208963937598664250128674381115
    FearlessGridWitness.S log_receipt_node_497
  have hE := exp_actual_node_497
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_498_value :
    gridNode 498 = (((1918163123361529902495839137271292079336/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 498
       (certifiedNodeIntegers.getD 617 0) =
       1918163123361529902495839137271292079336 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_498 :
    (95908361033482869984861999341868113541:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 498))^3 ∧
    (Real.log (gridNode 498))^3 ≤
        (95908361033482869984862077720659117855:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((28057440827372037736163300482672/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 498) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 498) ≤
        (((28057494646171985301618913948515/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_498_value]
  have hL := validLogNode_sound (1918163123361529902495839137271292079336/100000000000000000000000000000000000:ℚ) 14 95908361033482869984861999341868113541 95908361033482869984862077720659117855
    FearlessGridWitness.S log_receipt_node_498
  have hE := exp_actual_node_498
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_499_value :
    gridNode 499 = (((1956526385828760500545755920016717920922/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 499
       (certifiedNodeIntegers.getD 617 0) =
       1956526385828760500545755920016717920922 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_499 :
    (96487283184150577782827012520864135545:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 499))^3 ∧
    (Real.log (gridNode 499))^3 ≤
        (96487283184150577782827091214745439038:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((23823689313869899241258088745013/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 499) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 499) ≤
        (((23823735925592248131858234517988/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_499_value]
  have hL := validLogNode_sound (1956526385828760500545755920016717920922/100000000000000000000000000000000000:ℚ) 14 96487283184150577782827012520864135545 96487283184150577782827091214745439038
    FearlessGridWitness.S log_receipt_node_499
  have hE := exp_actual_node_499
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_500_value :
    gridNode 500 = (((1995656913545335710556671038417052279340/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 500
       (certifiedNodeIntegers.getD 617 0) =
       1995656913545335710556671038417052279340 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_500 :
    (97068530320256516364871997115189300715:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 500))^3 ∧
    (Real.log (gridNode 500))^3 ≤
        (97068530320256516364872076124792980512:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((20162723621846929822015347317877/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 500) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 500) ≤
        (((20162763859765872191899445524772/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_500_value]
  have hL := validLogNode_sound (1995656913545335710556671038417052279340/100000000000000000000000000000000000:ℚ) 14 97068530320256516364871997115189300715 97068530320256516364872076124792980512
    FearlessGridWitness.S log_receipt_node_500
  have hE := exp_actual_node_500
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_501_value :
    gridNode 501 = (((2035570051816242424767804459185393324926/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 501
       (certifiedNodeIntegers.getD 617 0) =
       2035570051816242424767804459185393324926 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_501 :
    (97652107101090141103309738638703244938:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 501))^3 ∧
    (Real.log (gridNode 501))^3 ≤
        (97652107101090141103309817964661377878:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((17007488307668325057313641691397/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 501) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 501) ≤
        (((17007522927637416436047754503847/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_501_value]
  have hL := validLogNode_sound (2035570051816242424767804459185393324926/100000000000000000000000000000000000:ℚ) 14 97652107101090141103309738638703244938 97652107101090141103309817964661377878
    FearlessGridWitness.S log_receipt_node_501
  have hE := exp_actual_node_501
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_502_value :
    gridNode 502 = (((2076281452852567273263160548369101191424/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 502
       (certifiedNodeIntegers.getD 617 0) =
       2076281452852567273263160548369101191424 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_502 :
    (98238018185940907370453022605265603787:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 502))^3 ∧
    (Real.log (gridNode 502))^3 ≤
        (98238018185940907370453102248210266977:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((14297265585320365826910505755552/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 502) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 502) ≤
        (((14297295270498544516664540474083/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_502_value]
  have hL := validLogNode_sound (2076281452852567273263160548369101191424/100000000000000000000000000000000000:ℚ) 14 98238018185940907370453022605265603787 98238018185940907370453102248210266977
    FearlessGridWitness.S log_receipt_node_502
  have hE := exp_actual_node_502
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_503_value :
    gridNode 503 = (((2117807081909618618728423759336483215252/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 503
       (certifiedNodeIntegers.getD 617 0) =
       2117807081909618618728423759336483215252 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_503 :
    (98826268234098270538614634528736013123:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 503))^3 ∧
    (Real.log (gridNode 503))^3 ≤
        (98826268234098270538614714489299282807:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((11977275641014972716720000158122/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 503) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 503) ≤
        (((11977301006601006941185591894138/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_503_value]
  have hL := validLogNode_sound (2117807081909618618728423759336483215252/100000000000000000000000000000000000:ℚ) 14 98826268234098270538614634528736013123 98826268234098270538614714489299282807
    FearlessGridWitness.S log_receipt_node_503
  have hE := exp_actual_node_503
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

#print axioms real_node_pair_496
#print axioms real_node_pair_497
#print axioms real_node_pair_498
#print axioms real_node_pair_499
#print axioms real_node_pair_500
#print axioms real_node_pair_501
#print axioms real_node_pair_502
#print axioms real_node_pair_503
end GPT6WitnessBridge
