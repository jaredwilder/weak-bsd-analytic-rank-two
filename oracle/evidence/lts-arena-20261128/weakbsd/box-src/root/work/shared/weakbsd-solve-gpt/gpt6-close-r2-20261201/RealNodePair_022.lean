import GridOriginalIndex
import LogReceipt_022
import ExpReceipt_022
/-! Exact original E2605 signed heat-kernel endpoint data:
    block 22, nodes 176 through 183.
    True real log-cube + true exp(-C*t) on the ACTUAL gridNode i.
    All numeric data are checked against the original 617 rows.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem real_grid_node_176_value :
    gridNode 176 = (((3263098849260830566852086247165898118/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 176
       (certifiedNodeIntegers.getD 617 0) =
       3263098849260830566852086247165898118 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_176 :
    (4233567071641974318092931125455220650:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 176))^3 ∧
    (Real.log (gridNode 176))^3 ≤
        (4233567071641974318092934621743054382:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((98618312751109738273654115765252987/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 176) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 176) ≤
        (((98618313072911041652879727703726481/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_176_value]
  have hL := validLogNode_sound (3263098849260830566852086247165898118/100000000000000000000000000000000000:ℚ) 5 4233567071641974318092931125455220650 4233567071641974318092934621743054382
    FearlessGridWitness.S log_receipt_node_176
  have hE := exp_actual_node_176
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_177_value :
    gridNode 177 = (((3328360826246047178189127972109216080/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 177
       (certifiedNodeIntegers.getD 617 0) =
       3328360826246047178189127972109216080 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_177 :
    (4306140940747096024092225882465583943:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 177))^3 ∧
    (Real.log (gridNode 177))^3 ≤
        (4306140940747096024092229418596832103:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((98590874615167037922056175377565438/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 177) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 177) ≤
        (((98590874943313043362608130933848267/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_177_value]
  have hL := validLogNode_sound (3328360826246047178189127972109216080/100000000000000000000000000000000000:ℚ) 5 4306140940747096024092225882465583943 4306140940747096024092229418596832103
    FearlessGridWitness.S log_receipt_node_177
  have hE := exp_actual_node_177
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_178_value :
    gridNode 178 = (((3394928042770968121752910531551400401/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 178
       (certifiedNodeIntegers.getD 617 0) =
       3394928042770968121752910531551400401 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_178 :
    (4379539504085818629454556592406798175:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 178))^3 ∧
    (Real.log (gridNode 178))^3 ≤
        (4379539504085818629454560168607202449:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((98562895581028340106548550412459590/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 178) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 178) ≤
        (((98562895915642278859283517682997999/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_178_value]
  have hL := validLogNode_sound (3394928042770968121752910531551400401/100000000000000000000000000000000000:ℚ) 5 4379539504085818629454556592406798175 4379539504085818629454560168607202449
    FearlessGridWitness.S log_receipt_node_178
  have hE := exp_actual_node_178
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_179_value :
    gridNode 179 = (((3462826603626387484187968742182428409/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 179
       (certifiedNodeIntegers.getD 617 0) =
       3462826603626387484187968742182428409 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_179 :
    (4453767420947597506492708769138498844:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 179))^3 ∧
    (Real.log (gridNode 179))^3 ≤
        (4453767420947597506492712385633801035:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((98534365146134112181740566366141331/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 179) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 179) ≤
        (((98534365487341533771981513802573748/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_179_value]
  have hL := validLogNode_sound (3462826603626387484187968742182428409/100000000000000000000000000000000000:ℚ) 5 4453767420947597506492708769138498844 4453767420947597506492712385633801035
    FearlessGridWitness.S log_receipt_node_179
  have hE := exp_actual_node_179
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_180_value :
    gridNode 180 = (((3532083135698915233871728117026076977/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 180
       (certifiedNodeIntegers.getD 617 0) =
       3532083135698915233871728117026076977 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_180 :
    (4528829350621888027519467926520321563:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 180))^3 ∧
    (Real.log (gridNode 180))^3 ≤
        (4528829350621888027519471583536263356:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((98505272610474529072284348580548904/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 180) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 180) ≤
        (((98505272958403341851622438367083716/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_180_value]
  have hL := validLogNode_sound (3532083135698915233871728117026076977/100000000000000000000000000000000000:ℚ) 5 4528829350621888027519467926520321563 4528829350621888027519471583536263356
    FearlessGridWitness.S log_receipt_node_180
  have hE := exp_actual_node_180
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_181_value :
    gridNode 181 = (((3602724798412893538549162679366598516/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 181
       (certifiedNodeIntegers.getD 617 0) =
       3602724798412893538549162679366598516 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_181 :
    (4604729952398145564847619578411901902:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 181))^3 ∧
    (Real.log (gridNode 181))^3 ≤
        (4604729952398145564847623276174225023:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((98475607073140944531527878202920691/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 181) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 181) ≤
        (((98475607427921456811785175090118129/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_181_value]
  have hL := validLogNode_sound (3602724798412893538549162679366598516/100000000000000000000000000000000000:ℚ) 5 4604729952398145564847619578411901902 4604729952398145564847623276174225023
    FearlessGridWitness.S log_receipt_node_181
  have hE := exp_actual_node_181
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_182_value :
    gridNode 182 = (((3674779294381151409320145932953930486/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 182
       (certifiedNodeIntegers.getD 617 0) =
       3674779294381151409320145932953930486 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_182 :
    (4681473885565825490789949238672875473:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 182))^3 ∧
    (Real.log (gridNode 182))^3 ≤
        (4681473885565825490789952977407321608:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((98445357428828089521445954274529413/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 182) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 182) ≤
        (((98445357790593051293558278127808014/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_182_value]
  have hL := validLogNode_sound (3674779294381151409320145932953930486/100000000000000000000000000000000000:ℚ) 5 4681473885565825490789949238672875473 4681473885565825490789952977407321608
    FearlessGridWitness.S log_receipt_node_182
  have hE := exp_actual_node_182
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_183_value :
    gridNode 183 = (((3748274880268774437506548851613009095/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 183
       (certifiedNodeIntegers.getD 617 0) =
       3748274880268774437506548851613009095 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_183 :
    (4759065809414383177659242421162877772:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 183))^3 ∧
    (Real.log (gridNode 183))^3 ≤
        (4759065809414383177659246201095188720:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((98414512364286776508352913773813815/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 183) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 183) ≤
        (((98414512733171421748650276783083041/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_183_value]
  have hL := validLogNode_sound (3748274880268774437506548851613009095/100000000000000000000000000000000000:ℚ) 5 4759065809414383177659242421162877772 4759065809414383177659246201095188720
    FearlessGridWitness.S log_receipt_node_183
  have hE := exp_actual_node_183
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

#print axioms real_node_pair_176
#print axioms real_node_pair_177
#print axioms real_node_pair_178
#print axioms real_node_pair_179
#print axioms real_node_pair_180
#print axioms real_node_pair_181
#print axioms real_node_pair_182
#print axioms real_node_pair_183
end GPT6WitnessBridge
