import GridOriginalIndex
import LogReceipt_017
import ExpReceipt_017
/-! Exact original E2605 signed heat-kernel endpoint data:
    block 17, nodes 136 through 143.
    True real log-cube + true exp(-C*t) on the ACTUAL gridNode i.
    All numeric data are checked against the original 617 rows.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem real_grid_node_136_value :
    gridNode 136 = (((1477826192632204489664772864784374870/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 136
       (certifiedNodeIntegers.getD 617 0) =
       1477826192632204489664772864784374870 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_136 :
    (1953372936042169405032923969169536110:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 136))^3 ∧
    (Real.log (gridNode 136))^3 ≤
        (1953372936042169405032925223332102855:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99371864945303656613639123933915100/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 136) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 136) ≤
        (((99371865092158001549031452932663980/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_136_value]
  have hL := validLogNode_sound (1477826192632204489664772864784374870/100000000000000000000000000000000000:ℚ) 3 1953372936042169405032923969169536110 1953372936042169405032925223332102855
    FearlessGridWitness.S log_receipt_node_136
  have hE := exp_actual_node_136
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_137_value :
    gridNode 137 = (((1507382716484848579458068322080062367/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 137
       (certifiedNodeIntegers.getD 617 0) =
       1507382716484848579458068322080062367 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_137 :
    (1996779653156660432994901980816275729:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 137))^3 ∧
    (Real.log (gridNode 137))^3 ≤
        (1996779653156660432994903258785354625:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99359342571517387517703685657124153/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 137) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 137) ≤
        (((99359342721289943344188506596415809/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_137_value]
  have hL := validLogNode_sound (1507382716484848579458068322080062367/100000000000000000000000000000000000:ℚ) 3 1996779653156660432994901980816275729 1996779653156660432994903258785354625
    FearlessGridWitness.S log_receipt_node_137
  have hE := exp_actual_node_137
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_138_value :
    gridNode 138 = (((1537530370814545551047229688521663614/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 138
       (certifiedNodeIntegers.getD 617 0) =
       1537530370814545551047229688521663614 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_138 :
    (2040824692926537467808495374614359660:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 138))^3 ∧
    (Real.log (gridNode 138))^3 ≤
        (2040824692926537467808496693083347108:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99346571375920433536214388053741656/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 138) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 138) ≤
        (((99346571528668804380414678647898890/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_138_value]
  have hL := validLogNode_sound (1537530370814545551047229688521663614/100000000000000000000000000000000000:ℚ) 3 2040824692926537467808495374614359660 2040824692926537467808496693083347108
    FearlessGridWitness.S log_receipt_node_138
  have hE := exp_actual_node_138
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_139_value :
    gridNode 139 = (((1568280978230836462068174282292096886/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 139
       (certifiedNodeIntegers.getD 617 0) =
       1568280978230836462068174282292096886 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_139 :
    (2085512714641255881786489617303388489:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 139))^3 ∧
    (Real.log (gridNode 139))^3 ≤
        (2085512714641255881786491040315860799:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99333546447536022928019168072925680/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 139) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 139) ≤
        (((99333546603318934444054880627422972/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_139_value]
  have hL := validLogNode_sound (1568280978230836462068174282292096886/100000000000000000000000000000000000:ℚ) 3 2085512714641255881786489617303388489 2085512714641255881786491040315860799
    FearlessGridWitness.S log_receipt_node_139
  have hE := exp_actual_node_139
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_140_value :
    gridNode 140 = (((1599646597795453191309537767937938823/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 140
       (certifiedNodeIntegers.getD 617 0) =
       1599646597795453191309537767937938823 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_140 :
    (2130848377590271047241670051788871474:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 140))^3 ∧
    (Real.log (gridNode 140))^3 ≤
        (2130848377590271047241671815231012070:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99320262779799131741083382236637712/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 140) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 140) ≤
        (((99320262938676452316013226288102736/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_140_value]
  have hL := validLogNode_sound (1599646597795453191309537767937938823/100000000000000000000000000000000000:ℚ) 3 2130848377590271047241670051788871474 2130848377590271047241671815231012070
    FearlessGridWitness.S log_receipt_node_140
  have hE := exp_actual_node_140
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_141_value :
    gridNode 141 = (((1631639529751362255135728523296697599/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 141
       (certifiedNodeIntegers.getD 617 0) =
       1631639529751362255135728523296697599 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_141 :
    (2176836341063038336486822733777788369:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 141))^3 ∧
    (Real.log (gridNode 141))^3 ≤
        (2176836341063038336486824528966280690:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99306715268750212341954646018606729/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 141) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 141) ≤
        (((99306715430782974676400198471230322/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_141_value]
  have hL := validLogNode_sound (1631639529751362255135728523296697599/100000000000000000000000000000000000:ℚ) 4 2176836341063038336486822733777788369 2176836341063038336486824528966280690
    FearlessGridWitness.S log_receipt_node_141
  have hE := exp_actual_node_141
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_142_value :
    gridNode 142 = (((1664272320346389500238443093762631550/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 142
       (certifiedNodeIntegers.getD 617 0) =
       1664272320346389500238443093762631550 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_142 :
    (2223481264349013121834732876136246958:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 142))^3 ∧
    (Real.log (gridNode 142))^3 ≤
        (2223481264349013121834734696878702527:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99292898711197009064062000378949552/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 142) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 142) ≤
        (((99292898876447432133575726674773416/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_142_value]
  have hL := validLogNode_sound (1664272320346389500238443093762631550/100000000000000000000000000000000000:ℚ) 4 2223481264349013121834732876136246958 2223481264349013121834734696878702527
    FearlessGridWitness.S log_receipt_node_142
  have hE := exp_actual_node_142
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_143_value :
    gridNode 143 = (((1697557766753317290243211955637884181/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 143
       (certifiedNodeIntegers.getD 617 0) =
       1697557766753317290243211955637884181 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_143 :
    (2270787806737650775598185986383240499:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 143))^3 ∧
    (Real.log (gridNode 143))^3 ≤
        (2270787806737650775598187832860252694:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99278807802843989897651793393268926/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 143) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 143) ≤
        (((99278807971375501300425435824823711/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_143_value]
  have hL := validLogNode_sound (1697557766753317290243211955637884181/100000000000000000000000000000000000:ℚ) 4 2270787806737650775598185986383240499 2270787806737650775598187832860252694
    FearlessGridWitness.S log_receipt_node_143
  have hE := exp_actual_node_143
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

#print axioms real_node_pair_136
#print axioms real_node_pair_137
#print axioms real_node_pair_138
#print axioms real_node_pair_139
#print axioms real_node_pair_140
#print axioms real_node_pair_141
#print axioms real_node_pair_142
#print axioms real_node_pair_143
end GPT6WitnessBridge
