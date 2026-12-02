import GridOriginalIndex
import LogReceipt_020
import ExpReceipt_020
/-! Exact original E2605 signed heat-kernel endpoint data:
    block 20, nodes 160 through 167.
    True real log-cube + true exp(-C*t) on the ACTUAL gridNode i.
    All numeric data are checked against the original 617 rows.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem real_grid_node_160_value :
    gridNode 160 = (((2376990696479787607146459385416944868/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 160
       (certifiedNodeIntegers.getD 617 0) =
       2376990696479787607146459385416944868 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_160 :
    (3180741601534165528244125877514848204:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 160))^3 ∧
    (Real.log (gridNode 160))^3 ≤
        (3180741601534165528244128189110110184:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((98991616382969888805536810735318523/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 160) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 160) ≤
        (((98991616618272040257007872346302020/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_160_value]
  have hL := validLogNode_sound (2376990696479787607146459385416944868/100000000000000000000000000000000000:ℚ) 4 3180741601534165528244125877514848204 3180741601534165528244128189110110184
    FearlessGridWitness.S log_receipt_node_160
  have hE := exp_actual_node_160
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_161_value :
    gridNode 161 = (((2424530510409383359289388573125283765/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 161
       (certifiedNodeIntegers.getD 617 0) =
       2424530510409383359289388573125283765 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_161 :
    (3240754026267603478973675279753153780:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 161))^3 ∧
    (Real.log (gridNode 161))^3 ≤
        (3240754026267603478973677620333653225:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((98971552771422618404704016395012953/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 161) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 161) ≤
        (((98971553011382168052505142144004723/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_161_value]
  have hL := validLogNode_sound (2424530510409383359289388573125283765/100000000000000000000000000000000000:ℚ) 4 3240754026267603478973675279753153780 3240754026267603478973677620333653225
    FearlessGridWitness.S log_receipt_node_161
  have hE := exp_actual_node_161
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_162_value :
    gridNode 162 = (((2473021120617571026475176344587789440/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 162
       (certifiedNodeIntegers.getD 617 0) =
       2473021120617571026475176344587789440 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_162 :
    (3301516596603356372061692413213070002:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 162))^3 ∧
    (Real.log (gridNode 162))^3 ≤
        (3301516596603356372061694782959400508:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((98951092076937678594517823564056499/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 162) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 162) ≤
        (((98951092321645819511542895469580813/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_162_value]
  have hL := validLogNode_sound (2473021120617571026475176344587789440/100000000000000000000000000000000000:ℚ) 4 3301516596603356372061692413213070002 3301516596603356372061694782959400508
    FearlessGridWitness.S log_receipt_node_162
  have hE := exp_actual_node_162
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_163_value :
    gridNode 163 = (((2522481543029922447004679871479545228/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 163
       (certifiedNodeIntegers.getD 617 0) =
       2522481543029922447004679871479545228 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_163 :
    (3363033971830879579820962791754231184:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 163))^3 ∧
    (Real.log (gridNode 163))^3 ≤
        (3363033971830879579820965190846987544:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((98930226526202592606933318029695785/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 163) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 163) ≤
        (((98930226775752263381790817386888544/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_163_value]
  have hL := validLogNode_sound (2522481543029922447004679871479545228/100000000000000000000000000000000000:ℚ) 4 3363033971830879579820962791754231184 3363033971830879579820965190846987544
    FearlessGridWitness.S log_receipt_node_163
  have hE := exp_actual_node_163
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_164_value :
    gridNode 164 = (((2572931173890520895944773468909136132/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 164
       (certifiedNodeIntegers.getD 617 0) =
       2572931173890520895944773468909136132 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_164 :
    (3425310811239628474564271929236263735:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 164))^3 ∧
    (Real.log (gridNode 164))^3 ≤
        (3425310811239628474564274357856049967:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((98908948197184864515710295307966168/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 164) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 164) ≤
        (((98908948451670781036357243055376753/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_164_value]
  have hL := validLogNode_sound (2572931173890520895944773468909136132/100000000000000000000000000000000000:ℚ) 4 3425310811239628474564271929236263735 3425310811239628474564274357856049967
    FearlessGridWitness.S log_receipt_node_164
  have hE := exp_actual_node_164
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_165_value :
    gridNode 165 = (((2624389797368331313863668938287318854/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 165
       (certifiedNodeIntegers.getD 617 0) =
       2624389797368331313863668938287318854 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_165 :
    (3488351774119058428604405339518742017:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 165))^3 ∧
    (Real.log (gridNode 165))^3 ≤
        (3488351774119058428604407797846223509:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((98887249016426779035705287039170777/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 165) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 165) ≤
        (((98887249275945466784776379721222254/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_165_value]
  have hL := validLogNode_sound (2624389797368331313863668938287318854/100000000000000000000000000000000000:ℚ) 4 3488351774119058428604405339518742017 3488351774119058428604407797846223509
    FearlessGridWitness.S log_receipt_node_165
  have hE := exp_actual_node_165
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_166_value :
    gridNode 166 = (((2676877593315697940140942317053065231/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 166
       (certifiedNodeIntegers.getD 617 0) =
       2676877593315697940140942317053065231 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_166 :
    (3552161519758624814254148536460924887:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 166))^3 ∧
    (Real.log (gridNode 166))^3 ≤
        (3552161519758624814254151024677144760:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((98865120756296769458845005846862352/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 166) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 166) ≤
        (((98865121020946596326044152293888933/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_166_value]
  have hL := validLogNode_sound (2676877593315697940140942317053065231/100000000000000000000000000000000000:ℚ) 4 3552161519758624814254148536460924887 3552161519758624814254151024677144760
    FearlessGridWitness.S log_receipt_node_166
  have hE := exp_actual_node_166
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_167_value :
    gridNode 167 = (((2730415145182011898943761163394126535/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 167
       (certifiedNodeIntegers.getD 617 0) =
       2730415145182011898943761163394126535 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_167 :
    (3616744707447783003826287033920301788:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 167))^3 ∧
    (Real.log (gridNode 167))^3 ≤
        (3616744707447783003826289552208455759:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((98842555032196903895992220890824817/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 167) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 167) ≤
        (((98842555302078113512833001949679057/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_167_value]
  have hL := validLogNode_sound (2730415145182011898943761163394126535/100000000000000000000000000000000000:ℚ) 4 3616744707447783003826287033920301788 3616744707447783003826289552208455759
    FearlessGridWitness.S log_receipt_node_167
  have hE := exp_actual_node_167
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

#print axioms real_node_pair_160
#print axioms real_node_pair_161
#print axioms real_node_pair_162
#print axioms real_node_pair_163
#print axioms real_node_pair_164
#print axioms real_node_pair_165
#print axioms real_node_pair_166
#print axioms real_node_pair_167
end GPT6WitnessBridge
