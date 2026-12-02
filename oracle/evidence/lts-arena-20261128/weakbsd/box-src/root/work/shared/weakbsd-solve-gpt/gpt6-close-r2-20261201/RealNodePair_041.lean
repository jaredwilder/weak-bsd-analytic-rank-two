import GridOriginalIndex
import LogReceipt_041
import ExpReceipt_041
/-! Exact original E2605 signed heat-kernel endpoint data:
    block 41, nodes 328 through 335.
    True real log-cube + true exp(-C*t) on the ACTUAL gridNode i.
    All numeric data are checked against the original 617 rows.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem real_grid_node_328_value :
    gridNode 328 = (((66199748255776538765614213552736083758/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 328
       (certifiedNodeIntegers.getD 617 0) =
       66199748255776538765614213552736083758 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_328 :
    (27402486489917027796514173017064645272:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 328))^3 ∧
    (Real.log (gridNode 328))^3 ≤
        (27402486489917027796514194874642594142:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((75407552409207165580482458115731836/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 328) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 328) ≤
        (((75407557401168316887556387856974410/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_328_value]
  have hL := validLogNode_sound (66199748255776538765614213552736083758/100000000000000000000000000000000000:ℚ) 9 27402486489917027796514173017064645272 27402486489917027796514194874642594142
    FearlessGridWitness.S log_receipt_node_328
  have hE := exp_actual_node_328
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_329_value :
    gridNode 329 = (((67523743220892069540926497823790805433/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 329
       (certifiedNodeIntegers.getD 617 0) =
       67523743220892069540926497823790805433 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_329 :
    (27653883888319338867221489613705353539:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 329))^3 ∧
    (Real.log (gridNode 329))^3 ≤
        (27653883888319338867221511604764384157:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((74983056864954744995234754574082910/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 329) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 329) ≤
        (((74983061928091593602961578717664835/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_329_value]
  have hL := validLogNode_sound (67523743220892069540926497823790805433/100000000000000000000000000000000000:ℚ) 9 27653883888319338867221489613705353539 27653883888319338867221511604764384157
    FearlessGridWitness.S log_receipt_node_329
  have hE := exp_actual_node_329
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_330_value :
    gridNode 330 = (((68874218085309910931745027780266621541/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 330
       (certifiedNodeIntegers.getD 617 0) =
       68874218085309910931745027780266621541 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_330 :
    (27906814192952467428835240269761803256:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 330))^3 ∧
    (Real.log (gridNode 330))^3 ≤
        (27906814192952467428835262394708250975:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((74552533118465962836874156198718151/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 330) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 330) ≤
        (((74552538253213564476249700653465186/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_330_value]
  have hL := validLogNode_sound (68874218085309910931745027780266621541/100000000000000000000000000000000000:ℚ) 9 27906814192952467428835240269761803256 27906814192952467428835262394708250975
    FearlessGridWitness.S log_receipt_node_330
  have hE := exp_actual_node_330
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_331_value :
    gridNode 331 = (((70251702447016109150379928335871953971/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 331
       (certifiedNodeIntegers.getD 617 0) =
       70251702447016109150379928335871953971 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_331 :
    (28161282063105868853668210499093630124:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 331))^3 ∧
    (Real.log (gridNode 331))^3 ≤
        (28161282063105868853668232758333829934:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((74115945351886515287674186518940566/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 331) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 331) ≤
        (((74115950558658037619992020357416462/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_331_value]
  have hL := validLogNode_sound (70251702447016109150379928335871953971/100000000000000000000000000000000000:ℚ) 9 28161282063105868853668210499093630124 28161282063105868853668232758333829934
    FearlessGridWitness.S log_receipt_node_331
  have hE := exp_actual_node_331
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_332_value :
    gridNode 332 = (((71656736495956431333387526902589393050/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 332
       (certifiedNodeIntegers.getD 617 0) =
       71656736495956431333387526902589393050 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_332 :
    (28417292158068998514033185815560469850:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 332))^3 ∧
    (Real.log (gridNode 332))^3 ≤
        (28417292158068998514033208209500756713:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((73673259645092943861057029206364368/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 332) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 332) ≤
        (((73673264924278486192264142330224135/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_332_value]
  have hL := validLogNode_sound (71656736495956431333387526902589393050/100000000000000000000000000000000000:ℚ) 9 28417292158068998514033185815560469850 28417292158068998514033208209500756713
    FearlessGridWitness.S log_receipt_node_332
  have hE := exp_actual_node_332
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_333_value :
    gridNode 333 = (((73089871225875559960055277440641180911/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 333
       (certifiedNodeIntegers.getD 617 0) =
       73089871225875559960055277440641180911 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_333 :
    (28674849137131311782242951733021957742:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 333))^3 ∧
    (Real.log (gridNode 333))^3 ≤
        (28674849137131311782242974262068667028:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((73224444076586463819086228528514880/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 333) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 333) ≤
        (((73224449428551847550345266530868177/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_333_value]
  have hL := validLogNode_sound (73089871225875559960055277440641180911/100000000000000000000000000000000000:ℚ) 9 28674849137131311782242951733021957742 28674849137131311782242974262068667028
    FearlessGridWitness.S log_receipt_node_333
  have hE := exp_actual_node_333
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_334_value :
    gridNode 334 = (((74551668650393071159256382989454004529/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 334
       (certifiedNodeIntegers.getD 617 0) =
       74551668650393071159256382989454004529 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_334 :
    (28933957659582264030610293765337729503:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 334))^3 ∧
    (Real.log (gridNode 334))^3 ≤
        (28933957659582264030610316429897196193:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((72769468826847442061672160973658370/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 334) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 334) ≤
        (((72769474251932972130497371295547159/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_334_value]
  have hL := validLogNode_sound (74551668650393071159256382989454004529/100000000000000000000000000000000000:ℚ) 9 28933957659582264030610293765337729503 28933957659582264030610316429897196193
    FearlessGridWitness.S log_receipt_node_334
  have hE := exp_actual_node_334
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_335_value :
    gridNode 335 = (((76042702023400932582441510649243084619/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 335
       (certifiedNodeIntegers.getD 617 0) =
       76042702023400932582441510649243084619 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_335 :
    (29194622384711310631447997426367420840:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 335))^3 ∧
    (Real.log (gridNode 335))^3 ≤
        (29194622384711310631448020226845979897:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((72308306284125897125987369906740628/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 335) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 335) ≤
        (((72308311782645094767707904560167810/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_335_value]
  have hL := validLogNode_sound (76042702023400932582441510649243084619/100000000000000000000000000000000000:ℚ) 9 29194622384711310631447997426367420840 29194622384711310631448020226845979897
    FearlessGridWitness.S log_receipt_node_335
  have hE := exp_actual_node_335
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

#print axioms real_node_pair_328
#print axioms real_node_pair_329
#print axioms real_node_pair_330
#print axioms real_node_pair_331
#print axioms real_node_pair_332
#print axioms real_node_pair_333
#print axioms real_node_pair_334
#print axioms real_node_pair_335
end GPT6WitnessBridge
