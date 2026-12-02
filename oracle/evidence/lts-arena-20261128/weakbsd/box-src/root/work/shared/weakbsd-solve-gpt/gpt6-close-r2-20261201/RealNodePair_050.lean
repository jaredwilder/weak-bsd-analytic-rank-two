import GridOriginalIndex
import LogReceipt_050
import ExpReceipt_050
/-! Exact original E2605 signed heat-kernel endpoint data:
    block 50, nodes 400 through 407.
    True real log-cube + true exp(-C*t) on the ACTUAL gridNode i.
    All numeric data are checked against the original 617 rows.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem real_grid_node_400_value :
    gridNode 400 = (((275466445285357651215711136796991529449/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 400
       (certifiedNodeIntegers.getD 617 0) =
       275466445285357651215711136796991529449 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_400 :
    (49699087523971336378814463241842352408:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 400))^3 ∧
    (Real.log (gridNode 400))^3 ≤
        (49699087523971336378814502972385917113:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((30896263513986552432150102676986237/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 400) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 400) ≤
        (((30896272024871607461291018823664045/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_400_value]
  have hL := validLogNode_sound (275466445285357651215711136796991529449/100000000000000000000000000000000000:ℚ) 11 49699087523971336378814463241842352408 49699087523971336378814502972385917113
    FearlessGridWitness.S log_receipt_node_400
  have hE := exp_actual_node_400
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_401_value :
    gridNode 401 = (((280975774191064804240025359532931360037/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 401
       (certifiedNodeIntegers.getD 617 0) =
       280975774191064804240025359532931360037 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_401 :
    (50072763314840438426264805505656777233:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 401))^3 ∧
    (Real.log (gridNode 401))^3 ≤
        (50072763314840438426264845435101375842:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((30178946819354448228995224468613704/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 401) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 401) ≤
        (((30178955298908586342672651379873378/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_401_value]
  have hL := validLogNode_sound (280975774191064804240025359532931360037/100000000000000000000000000000000000:ℚ) 11 50072763314840438426264805505656777233 50072763314840438426264845435101375842
    FearlessGridWitness.S log_receipt_node_401
  have hE := exp_actual_node_401
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_402_value :
    gridNode 402 = (((286595289674886100324825866723589987237/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 402
       (certifiedNodeIntegers.getD 617 0) =
       286595289674886100324825866723589987237 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_402 :
    (50448307480781144771142138826690846682:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 402))^3 ∧
    (Real.log (gridNode 402))^3 ≤
        (50448307480781144771142178955533110809:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((29464437966415972178107028049229519/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 402) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 402) ≤
        (((29464446410786316329129158551459546/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_402_value]
  have hL := validLogNode_sound (286595289674886100324825866723589987237/100000000000000000000000000000000000:ℚ) 11 50448307480781144771142138826690846682 50448307480781144771142178955533110809
    FearlessGridWitness.S log_receipt_node_402
  have hE := exp_actual_node_402
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_403_value :
    gridNode 403 = (((292327195468383822331322384058061786981/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 403
       (certifiedNodeIntegers.getD 617 0) =
       292327195468383822331322384058061786981 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_403 :
    (50825724681082910785759248718804196521:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 403))^3 ∧
    (Real.log (gridNode 403))^3 ≤
        (50825724681082910785759289047540757769:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((28753063573402513557771589114725904/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 403) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 403) ≤
        (((28753071978706177644038538486553318/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_403_value]
  have hL := validLogNode_sound (292327195468383822331322384058061786981/100000000000000000000000000000000000:ℚ) 11 50825724681082910785759248718804196521 50825724681082910785759289047540757769
    FearlessGridWitness.S log_receipt_node_403
  have hE := exp_actual_node_403
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_404_value :
    gridNode 404 = (((298173739377751498777948831739223022720/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 404
       (certifiedNodeIntegers.getD 617 0) =
       298173739377751498777948831739223022720 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_404 :
    (51205019575035191842428920695856461947:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 404))^3 ∧
    (Real.log (gridNode 404))^3 ≤
        (51205019575035191842428961224983952301:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((28045152575703212819090965223319971/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 404) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 404) ≤
        (((28045160938032474449527872698035115/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_404_value]
  have hL := validLogNode_sound (298173739377751498777948831739223022720/100000000000000000000000000000000000:ℚ) 11 51205019575035191842428920695856461947 51205019575035191842428961224983952301
    FearlessGridWitness.S log_receipt_node_404
  have hE := exp_actual_node_404
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_405_value :
    gridNode 405 = (((304137214165306528753507808374007483174/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 405
       (certifiedNodeIntegers.getD 617 0) =
       304137214165306528753507808374007483174 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_405 :
    (51586196821927443313463940271707278725:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 405))^3 ∧
    (Real.log (gridNode 405))^3 ≤
        (51586196821927443313463981001722330164:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((27341035778716556365492267835631743/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 405) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 405) ≤
        (((27341044094144275013764307239303697/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_405_value]
  have hL := validLogNode_sound (304137214165306528753507808374007483174/100000000000000000000000000000000000:ℚ) 11 51586196821927443313463940271707278725 51586196821927443313463981001722330164
    FearlessGridWitness.S log_receipt_node_405
  have hE := exp_actual_node_405
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_406_value :
    gridNode 406 = (((310219958448612659328577964541487632837/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 406
       (certifiedNodeIntegers.getD 617 0) =
       310219958448612659328577964541487632837 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_406 :
    (51969261081049120571177092960216282409:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 406))^3 ∧
    (Real.log (gridNode 406))^3 ≤
        (51969261081049120571177133891615526552:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((26641045390171313599880435180722458/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 406) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 406) ≤
        (((26641053654756589486013333414519793/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_406_value]
  have hL := validLogNode_sound (310219958448612659328577964541487632837/100000000000000000000000000000000000:ℚ) 11 51969261081049120571177092960216282409 51969261081049120571177133891615526552
    FearlessGridWitness.S log_receipt_node_406
  have hE := exp_actual_node_406
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_407_value :
    gridNode 407 = (((316424357617584912515149523832317385493/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 407
       (certifiedNodeIntegers.getD 617 0) =
       316424357617584912515149523832317385493 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_407 :
    (52354217011689678987881164275243107426:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 407))^3 ∧
    (Real.log (gridNode 407))^3 ≤
        (52354217011689678987881205408523177223:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((25945514532360171096324065055370979/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 407) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 407) ≤
        (((25945522742154238945443765115367708/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_407_value]
  have hL := validLogNode_sound (316424357617584912515149523832317385493/100000000000000000000000000000000000:ℚ) 11 52354217011689678987881164275243107426 52354217011689678987881205408523177223
    FearlessGridWitness.S log_receipt_node_407
  have hE := exp_actual_node_407
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

#print axioms real_node_pair_400
#print axioms real_node_pair_401
#print axioms real_node_pair_402
#print axioms real_node_pair_403
#print axioms real_node_pair_404
#print axioms real_node_pair_405
#print axioms real_node_pair_406
#print axioms real_node_pair_407
end GPT6WitnessBridge
