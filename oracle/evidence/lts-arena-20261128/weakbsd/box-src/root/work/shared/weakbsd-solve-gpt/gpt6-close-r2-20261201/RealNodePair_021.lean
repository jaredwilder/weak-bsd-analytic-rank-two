import GridOriginalIndex
import LogReceipt_021
import ExpReceipt_021
/-! Exact original E2605 signed heat-kernel endpoint data:
    block 21, nodes 168 through 175.
    True real log-cube + true exp(-C*t) on the ACTUAL gridNode i.
    All numeric data are checked against the original 617 rows.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem real_grid_node_168_value :
    gridNode 168 = (((2785023448085652136922636386662009065/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 168
       (certifiedNodeIntegers.getD 617 0) =
       2785023448085652136922636386662009065 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_168 :
    (3682105996475988369633606345745113787:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 168))^3 ∧
    (Real.log (gridNode 168))^3 ≤
        (3682105996475988369633608894299828854:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((98819543299726047170356640148111705/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 168) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 168) ≤
        (((98819543574940792772448838249738101/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_168_value]
  have hL := validLogNode_sound (2785023448085652136922636386662009065/100000000000000000000000000000000000:ℚ) 4 3682105996475988369633606345745113787 3682105996475988369633608894299828854
    FearlessGridWitness.S log_receipt_node_168
  have hE := exp_actual_node_168
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_169_value :
    gridNode 169 = (((2840723917047365179661089114395249246/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 169
       (certifiedNodeIntegers.getD 617 0) =
       2840723917047365179661089114395249246 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_169 :
    (3748250046132696283988891985738362660:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 169))^3 ∧
    (Real.log (gridNode 169))^3 ≤
        (3748250046132696283988894564811096886:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((98796076851798263636502359696447163/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 169) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 169) ≤
        (((98796077132450642458483207856814221/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_169_value]
  have hL := validLogNode_sound (2840723917047365179661089114395249246/100000000000000000000000000000000000:ℚ) 4 3748250046132696283988891985738362660 3748250046132696283988894564811096886
    FearlessGridWitness.S log_receipt_node_169
  have hE := exp_actual_node_169
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_170_value :
    gridNode 170 = (((2897538395388312483254310896683154230/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 170
       (certifiedNodeIntegers.getD 617 0) =
       2897538395388312483254310896683154230 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_170 :
    (3815181515707362119204929467495014434:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 170))^3 ∧
    (Real.log (gridNode 170))^3 ≤
        (3815181515707362119204932077602885546:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((98772146815716034916288082183455784/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 170) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 170) ≤
        (((98772147101912123124388817273151862/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_170_value]
  have hL := validLogNode_sound (2897538395388312483254310896683154230/100000000000000000000000000000000000:ℚ) 4 3815181515707362119204929467495014434 3815181515707362119204932077602885546
    FearlessGridWitness.S log_receipt_node_170
  have hE := exp_actual_node_170
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_171_value :
    gridNode 171 = (((2955489163296078732919397114616817314/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 171
       (certifiedNodeIntegers.getD 617 0) =
       2955489163296078732919397114616817314 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_171 :
    (3882905064489441247594504303707144880:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 171))^3 ∧
    (Real.log (gridNode 171))^3 ≤
        (3882905064489441247594506946539513570:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((98747744150197876087637934674698202/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 171) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 171) ≤
        (((98747744442045764254758143915914282/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_171_value]
  have hL := validLogNode_sound (2955489163296078732919397114616817314/100000000000000000000000000000000000:ℚ) 4 3882905064489441247594504303707144880 3882905064489441247594506946539513570
    FearlessGridWitness.S log_receipt_node_171
  have hE := exp_actual_node_171
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_172_value :
    gridNode 172 = (((3014598946562000307577785056909153660/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 172
       (certifiedNodeIntegers.getD 617 0) =
       3014598946562000307577785056909153660 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_172 :
    (3951425351768389041470402003355290122:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 172))^3 ∧
    (Real.log (gridNode 172))^3 ≤
        (3951425351768389041470404685501554863:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((98722859642359944273782903611432717/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 172) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 172) ≤
        (((98722859939969773401816544518310699/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_172_value]
  have hL := validLogNode_sound (3014598946562000307577785056909153660/100000000000000000000000000000000000:ℚ) 4 3951425351768389041470402003355290122 3951425351768389041470404685501554863
    FearlessGridWitness.S log_receipt_node_172
  have hE := exp_actual_node_172
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_173_value :
    gridNode 173 = (((3074890925493240313729340758047336733/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 173
       (certifiedNodeIntegers.getD 617 0) =
       3074890925493240313729340758047336733 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_173 :
    (4020747036833660873145408060922268792:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 173))^3 ∧
    (Real.log (gridNode 173))^3 ≤
        (4020747036833660873145410808437440217:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((98697483904651244901001869054835007/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 173) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 173) ≤
        (((98697484208135242995019220863036874/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_173_value]
  have hL := validLogNode_sound (3074890925493240313729340758047336733/100000000000000000000000000000000000:ℚ) 4 4020747036833660873145408060922268792 4020747036833660873145410808437440217
    FearlessGridWitness.S log_receipt_node_173
  have hE := exp_actual_node_173
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_174_value :
    gridNode 174 = (((3136388744003105120003927573208283467/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 174
       (certifiedNodeIntegers.getD 617 0) =
       3136388744003105120003927573208283467 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_174 :
    (4090874778974712114932307916921224020:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 174))^3 ∧
    (Real.log (gridNode 174))^3 ≤
        (4090874778974712114932310829565071120:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((98671607371742053165007472151244948/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 174) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 174) ≤
        (((98671607681214572363746121194209612/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_174_value]
  have hL := validLogNode_sound (3136388744003105120003927573208283467/100000000000000000000000000000000000:ℚ) 4 4090874778974712114932307916921224020 4090874778974712114932310829565071120
    FearlessGridWitness.S log_receipt_node_174
  have hE := exp_actual_node_174
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_175_value :
    gridNode 175 = (((3199116518883167222404006124672449136/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 175
       (certifiedNodeIntegers.getD 617 0) =
       3199116518883167222404006124672449136 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_175 :
    (4161813237480998139143886819878325751:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 175))^3 ∧
    (Real.log (gridNode 175))^3 ≤
        (4161813237480998139143890264123187009:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((98645220297365181514713294039452896/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 175) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 175) ≤
        (((98645220612942735781668026467633589/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_175_value]
  have hL := validLogNode_sound (3199116518883167222404006124672449136/100000000000000000000000000000000000:ℚ) 4 4161813237480998139143886819878325751 4161813237480998139143890264123187009
    FearlessGridWitness.S log_receipt_node_175
  have hE := exp_actual_node_175
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

#print axioms real_node_pair_168
#print axioms real_node_pair_169
#print axioms real_node_pair_170
#print axioms real_node_pair_171
#print axioms real_node_pair_172
#print axioms real_node_pair_173
#print axioms real_node_pair_174
#print axioms real_node_pair_175
end GPT6WitnessBridge
