import GridOriginalIndex
import LogReceipt_005
import ExpReceipt_005
/-! Exact original E2605 signed heat-kernel endpoint data:
    block 5, nodes 40 through 47.
    True real log-cube + true exp(-C*t) on the ACTUAL gridNode i.
    All numeric data are checked against the original 617 rows.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem real_grid_node_040_value :
    gridNode 40 = (((220803966361485219782657761142837210/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 40
       (certifiedNodeIntegers.getD 617 0) =
       220803966361485219782657761142837210 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_040 :
    (49699087523971336378814466836169498:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 40))^3 ∧
    (Real.log (gridNode 40))^3 ≤
        (49699087523971336378814502954845470:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99905897820398368184289489477778706/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 40) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 40) ≤
        (((99905897842457986688374135934960425/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_040_value]
  have hL := validLogNode_sound (220803966361485219782657761142837210/100000000000000000000000000000000000:ℚ) 1 49699087523971336378814466836169498 49699087523971336378814502954845470
    FearlessGridWitness.S log_receipt_node_040
  have hE := exp_actual_node_040
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_041_value :
    gridNode 41 = (((225220045688714924178310916365693954/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 41
       (certifiedNodeIntegers.getD 617 0) =
       225220045688714924178310916365693954 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_041 :
    (53520481425619194915066748894316835:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 41))^3 ∧
    (Real.log (gridNode 41))^3 ≤
        (53520481425619194915066786841500778:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99904016680316580010764066171455842/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 41) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 41) ≤
        (((99904016702816967214524873325746453/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_041_value]
  have hL := validLogNode_sound (225220045688714924178310916365693954/100000000000000000000000000000000000:ℚ) 1 53520481425619194915066748894316835 53520481425619194915066786841500778
    FearlessGridWitness.S log_receipt_node_041
  have hE := exp_actual_node_041
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_042_value :
    gridNode 42 = (((229724446602489222661877134693007833/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 42
       (certifiedNodeIntegers.getD 617 0) =
       229724446602489222661877134693007833 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_042 :
    (57532906194937318275525099152593559:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 42))^3 ∧
    (Real.log (gridNode 42))^3 ≤
        (57532906194937318275525138973433817:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99902097953923053137351596763234462/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 42) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 42) ≤
        (((99902097976873007306880323770863737/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_042_value]
  have hL := validLogNode_sound (229724446602489222661877134693007833/100000000000000000000000000000000000:ℚ) 1 57532906194937318275525099152593559 57532906194937318275525138973433817
    FearlessGridWitness.S log_receipt_node_042
  have hE := exp_actual_node_042
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_043_value :
    gridNode 43 = (((234318935534539007115114677386867989/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 43
       (certifiedNodeIntegers.getD 617 0) =
       234318935534539007115114677386867989 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_043 :
    (61741021121381078772975031470635243:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 43))^3 ∧
    (Real.log (gridNode 43))^3 ≤
        (61741021121381078772975073210280162:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99900140890965015409325535389762257/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 43) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 43) ≤
        (((99900140914373510085389457822624020/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_043_value]
  have hL := validLogNode_sound (234318935534539007115114677386867989/100000000000000000000000000000000000:ℚ) 1 61741021121381078772975031470635243 61741021121381078772975073210280162
    FearlessGridWitness.S log_receipt_node_043
  have hE := exp_actual_node_043
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_044_value :
    gridNode 44 = (((239005314245229787257416970934605348/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 44
       (certifiedNodeIntegers.getD 617 0) =
       239005314245229787257416970934605348 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_044 :
    (66149485494405848720202059708077459:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 44))^3 ∧
    (Real.log (gridNode 44))^3 ≤
        (66149485494405848720202103411675384:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99898144726244122499471229019810003/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 44) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 44) ≤
        (((99898144750120309975135918182264059/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_044_value]
  have hL := validLogNode_sound (239005314245229787257416970934605348/100000000000000000000000000000000000:ℚ) 1 66149485494405848720202059708077459 66149485494405848720202103411675384
    FearlessGridWitness.S log_receipt_node_044
  have hE := exp_actual_node_044
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_045_value :
    gridNode 45 = (((243785420530134383002565310353297454/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 45
       (certifiedNodeIntegers.getD 617 0) =
       243785420530134383002565310353297454 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_045 :
    (70762958603467000429991697724555780:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 45))^3 ∧
    (Real.log (gridNode 45))^3 ≤
        (70762958603467000429991743437255056:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99896108679319946858953237895954517/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 45) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 45) ≤
        (((99896108703673161725633737758057204/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_045_value]
  have hL := validLogNode_sound (243785420530134383002565310353297454/100000000000000000000000000000000000:ℚ) 1 70762958603467000429991697724555780 70762958603467000429991743437255056
    FearlessGridWitness.S log_receipt_node_045
  have hE := exp_actual_node_045
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_046_value :
    gridNode 46 = (((248661128940737070662616616560363403/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 46
       (certifiedNodeIntegers.getD 617 0) =
       248661128940737070662616616560363403 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_046 :
    (75586099738019906215129459379705778:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 46))^3 ∧
    (Real.log (gridNode 46))^3 ≤
        (75586099738019906215129507146654750:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99894031954207633256145832240233595/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 46) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 46) ≤
        (((99894031979047396019409507394734862/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_046_value]
  have hL := validLogNode_sound (248661128940737070662616616560363403/100000000000000000000000000000000000:ℚ) 1 75586099738019906215129459379705778 75586099738019906215129507146654750
    FearlessGridWitness.S log_receipt_node_046
  have hE := exp_actual_node_046
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_047_value :
    gridNode 47 = (((253634351519551812075868948891570671/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 47
       (certifiedNodeIntegers.getD 617 0) =
       253634351519551812075868948891570671 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_047 :
    (80623568187519938388400858533163029:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 47))^3 ∧
    (Real.log (gridNode 47))^3 ≤
        (80623568187519938388400908399510042:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99891913739069608136054949564769212/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 47) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 47) ≤
        (((99891913764405628902523920361500640/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_047_value]
  have hL := validLogNode_sound (253634351519551812075868948891570671/100000000000000000000000000000000000:ℚ) 1 80623568187519938388400858533163029 80623568187519938388400908399510042
    FearlessGridWitness.S log_receipt_node_047
  have hE := exp_actual_node_047
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

#print axioms real_node_pair_040
#print axioms real_node_pair_041
#print axioms real_node_pair_042
#print axioms real_node_pair_043
#print axioms real_node_pair_044
#print axioms real_node_pair_045
#print axioms real_node_pair_046
#print axioms real_node_pair_047
end GPT6WitnessBridge
