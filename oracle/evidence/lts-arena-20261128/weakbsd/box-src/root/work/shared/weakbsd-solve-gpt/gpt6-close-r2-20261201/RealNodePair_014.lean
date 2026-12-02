import GridOriginalIndex
import LogReceipt_014
import ExpReceipt_014
/-! Exact original E2605 signed heat-kernel endpoint data:
    block 14, nodes 112 through 119.
    True real log-cube + true exp(-C*t) on the ACTUAL gridNode i.
    All numeric data are checked against the original 617 rows.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem real_grid_node_112_value :
    gridNode 112 = (((918796299398292004719543670105254571/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 112
       (certifiedNodeIntegers.getD 617 0) =
       918796299398292004719543670105254571 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_112 :
    (1090994369326218776187735119628543090:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 112))^3 ∧
    (Real.log (gridNode 112))^3 ≤
        (1090994369326218776187735969139801873:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99609009631946282371588117303765568/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 112) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 112) ≤
        (((99609009723466671850193483427804030/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_112_value]
  have hL := validLogNode_sound (918796299398292004719543670105254571/100000000000000000000000000000000000:ℚ) 3 1090994369326218776187735119628543090 1090994369326218776187735969139801873
    FearlessGridWitness.S log_receipt_node_112
  have hE := exp_actual_node_112
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_113_value :
    gridNode 113 = (((937172225386257844813934543507359662/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 113
       (certifiedNodeIntegers.getD 617 0) =
       937172225386257844813934543507359662 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_113 :
    (1120479129548057333546597727215484736:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 113))^3 ∧
    (Real.log (gridNode 113))^3 ≤
        (1120479129548057333546598591964309943:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99601205437633618762050634602066577/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 113) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 113) ≤
        (((99601205530977102156931038807720352/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_113_value]
  have hL := validLogNode_sound (937172225386257844813934543507359662/100000000000000000000000000000000000:ℚ) 3 1120479129548057333546597727215484736 1120479129548057333546598591964309943
    FearlessGridWitness.S log_receipt_node_113
  have hE := exp_actual_node_113
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_114_value :
    gridNode 114 = (((955915669893983001710213234377506855/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 114
       (certifiedNodeIntegers.getD 617 0) =
       955915669893983001710213234377506855 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_114 :
    (1150490389478352962250223400806458816:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 114))^3 ∧
    (Real.log (gridNode 114))^3 ≤
        (1150490389478352962250224280928295482:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99593245789345197767337033208909798/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 114) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 114) ≤
        (((99593245884547942078477947370148395/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_114_value]
  have hL := validLogNode_sound (955915669893983001710213234377506855/100000000000000000000000000000000000:ℚ) 3 1150490389478352962250223400806458816 1150490389478352962250224280928295482
    FearlessGridWitness.S log_receipt_node_114
  have hE := exp_actual_node_114
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_115_value :
    gridNode 115 = (((975033983291862661744417499065056992/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 115
       (certifiedNodeIntegers.getD 617 0) =
       975033983291862661744417499065056992 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_115 :
    (1181032808406561034611397654261100920:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 115))^3 ∧
    (Real.log (gridNode 115))^3 ≤
        (1181032808406561034611398549891394081:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99585127603397508318473849313246712/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 115) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 115) ≤
        (((99585127700496392009580302255342778/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_115_value]
  have hL := validLogNode_sound (975033983291862661744417499065056992/100000000000000000000000000000000000:ℚ) 3 1181032808406561034611397654261100920 1181032808406561034611398549891394081
    FearlessGridWitness.S log_receipt_node_115
  have hE := exp_actual_node_115
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_116_value :
    gridNode 116 = (((994534662957699914979305849046358131/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 116
       (certifiedNodeIntegers.getD 617 0) =
       994534662957699914979305849046358131 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_116 :
    (1212111045622136922942906001439046590:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 116))^3 ∧
    (Real.log (gridNode 116))^3 ≤
        (1212111045622136922942906912713241279:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99576847735456166105061932799995510/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 116) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 116) ≤
        (((99576847834488792855279725008521808/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_116_value]
  have hL := validLogNode_sound (994534662957699914979305849046358131/100000000000000000000000000000000000:ℚ) 3 1212111045622136922942906001439046590 1212111045622136922942906912713241279
    FearlessGridWitness.S log_receipt_node_116
  have hE := exp_actual_node_116
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_117_value :
    gridNode 117 = (((1014425356216853913278891966027285293/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 117
       (certifiedNodeIntegers.getD 617 0) =
       1014425356216853913278891966027285293 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_117 :
    (1243729760414535999557533956199931411:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 117))^3 ∧
    (Real.log (gridNode 117))^3 ≤
        (1243729760414535999557534883253472663:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99568402979364021515349331690927330/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 117) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 117) ≤
        (((99568403080368734226864808522550401/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_117_value]
  have hL := validLogNode_sound (1014425356216853913278891966027285293/100000000000000000000000000000000000:ℚ) 3 1243729760414535999557533956199931411 1243729760414535999557534883253472663
    FearlessGridWitness.S log_receipt_node_117
  have hE := exp_actual_node_117
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_118_value :
    gridNode 118 = (((1034713863341190991544469805347830998/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 118
       (certifiedNodeIntegers.getD 617 0) =
       1034713863341190991544469805347830998 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_118 :
    (1275893612073213636768067032403390958:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 118))^3 ∧
    (Real.log (gridNode 118))^3 ≤
        (1275893612073213636768067975371723810:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99559790065947479260020634006497759/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 118) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 118) ≤
        (((99559790168963374325891065892693716/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_118_value]
  have hL := validLogNode_sound (1034713863341190991544469805347830998/100000000000000000000000000000000000:ℚ) 3 1275893612073213636768067032403390958 1275893612073213636768067975371723810
    FearlessGridWitness.S log_receipt_node_118
  have hE := exp_actual_node_118
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_119_value :
    gridNode 119 = (((1055408140608014811375359201454787617/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 119
       (certifiedNodeIntegers.getD 617 0) =
       1055408140608014811375359201454787617 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_119 :
    (1308607259887625206887290743909060821:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 119))^3 ∧
    (Real.log (gridNode 119))^3 ≤
        (1308607259887625206887291702927630289:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99551005661800659825775019437646817/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 119) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 119) ≤
        (((99551005766867601662398261656655568/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_119_value]
  have hL := validLogNode_sound (1055408140608014811375359201454787617/100000000000000000000000000000000000:ℚ) 3 1308607259887625206887290743909060821 1308607259887625206887291702927630289
    FearlessGridWitness.S log_receipt_node_119
  have hE := exp_actual_node_119
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

#print axioms real_node_pair_112
#print axioms real_node_pair_113
#print axioms real_node_pair_114
#print axioms real_node_pair_115
#print axioms real_node_pair_116
#print axioms real_node_pair_117
#print axioms real_node_pair_118
#print axioms real_node_pair_119
end GPT6WitnessBridge
