import GridOriginalIndex
import LogReceipt_059
import ExpReceipt_059
/-! Exact original E2605 signed heat-kernel endpoint data:
    block 59, nodes 472 through 479.
    True real log-cube + true exp(-C*t) on the ACTUAL gridNode i.
    All numeric data are checked against the original 617 rows.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem real_grid_node_472_value :
    gridNode 472 = (((1146254547448819893672526980657639772645/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 472
       (certifiedNodeIntegers.getD 617 0) =
       1146254547448819893672526980657639772645 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_472 :
    (81657191172685672753156285069075902060:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 472))^3 ∧
    (Real.log (gridNode 472))^3 ≤
        (81657191172685672753156350448213645083:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((754096799102020402209094149939414/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 472) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 472) ≤
        (((754097663489400993387379088565481/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_472_value]
  have hL := validLogNode_sound (1146254547448819893672526980657639772645/100000000000000000000000000000000000:ℚ) 13 81657191172685672753156285069075902060 81657191172685672753156350448213645083
    FearlessGridWitness.S log_receipt_node_472
  have hE := exp_actual_node_472
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_473_value :
    gridNode 473 = (((1169179638397796291545977520270792568097/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 473
       (certifiedNodeIntegers.getD 617 0) =
       1169179638397796291545977520270792568097 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_473 :
    (82177299112558215846829756835475274163:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 473))^3 ∧
    (Real.log (gridNode 473))^3 ≤
        (82177299112558215846829822491936726370:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((683873285983777681602754351636840/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 473) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 473) ≤
        (((683874085554966319114194082655706/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_473_value]
  have hL := validLogNode_sound (1169179638397796291545977520270792568097/100000000000000000000000000000000000:ℚ) 13 82177299112558215846829756835475274163 82177299112558215846829822491936726370
    FearlessGridWitness.S log_receipt_node_473
  have hE := exp_actual_node_473
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_474_value :
    gridNode 474 = (((1192563231165752217376897070676208419458/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 474
       (certifiedNodeIntegers.getD 617 0) =
       1192563231165752217376897070676208419458 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_474 :
    (82699610896343150044450776656898194204:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 474))^3 ∧
    (Real.log (gridNode 474))^3 ≤
        (82699610896343150044450842591270283550:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((618977912609753951197728160974101/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 474) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 474) ≤
        (((618978650780493590872226220655480/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_474_value]
  have hL := validLogNode_sound (1192563231165752217376897070676208419458/100000000000000000000000000000000000:ℚ) 13 82699610896343150044450776656898194204 82699610896343150044450842591270283550
    FearlessGridWitness.S log_receipt_node_474
  have hE := exp_actual_node_474
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_475_value :
    gridNode 475 = (((1216414495789067261724435012089732587847/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 475
       (certifiedNodeIntegers.getD 617 0) =
       1216414495789067261724435012089732587847 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_475 :
    (83224131183329930718332130047204297235:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 475))^3 ∧
    (Real.log (gridNode 475))^3 ≤
        (83224131183329930718332196260073952469:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((559124670347717628837420642641760/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 475) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 475) ≤
        (((559125350475485251638706244346504/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_475_value]
  have hL := validLogNode_sound (1216414495789067261724435012089732587847/100000000000000000000000000000000000:ℚ) 13 83224131183329930718332130047204297235 83224131183329930718332196260073952469
    FearlessGridWitness.S log_receipt_node_475
  have hE := exp_actual_node_475
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_476_value :
    gridNode 476 = (((1240742785704848606958923712331527239603/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 476
       (certifiedNodeIntegers.getD 617 0) =
       1240742785704848606958923712331527239603 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_476 :
    (83750864632808013240786602520253219083:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 476))^3 ∧
    (Real.log (gridNode 476))^3 ≤
        (83750864632808013240786669012207368948:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((504032833766103028929174774392683/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 476) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 476) ≤
        (((504033459141593247576421460657892/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_476_value]
  have hL := validLogNode_sound (1240742785704848606958923712331527239603/100000000000000000000000000000000000:ℚ) 13 83750864632808013240786602520253219083 83750864632808013240786669012207368948
    FearlessGridWitness.S log_receipt_node_476
  have hE := exp_actual_node_476
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_477_value :
    gridNode 477 = (((1265557641418945579098102186578157784395/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 477
       (certifiedNodeIntegers.getD 617 0) =
       1265557641418945579098102186578157784395 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_477 :
    (84279815904066852984126979589904593720:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 477))^3 ∧
    (Real.log (gridNode 477))^3 ≤
        (84279815904066852984127046361530168055:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((453427655153065687599975772009450/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 477) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 477) ≤
        (((453428228992262610450508435352453/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_477_value]
  have hL := validLogNode_sound (1265557641418945579098102186578157784395/100000000000000000000000000000000000:ℚ) 13 84279815904066852984126979589904593720 84279815904066852984127046361530168055
    FearlessGridWitness.S log_receipt_node_477
  have hE := exp_actual_node_477
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_478_value :
    gridNode 478 = (((1290868794247324490680064230309720940082/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 478
       (certifiedNodeIntegers.getD 617 0) =
       1290868794247324490680064230309720940082 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_478 :
    (84810989656395905320666046770018046762:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 478))^3 ∧
    (Real.log (gridNode 478))^3 ≤
        (84810989656395905320666113821901985599:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((407041007780026331004664674836286/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 478) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 478) ≤
        (((407041533216900388182152299851823/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_478_value]
  have hL := validLogNode_sound (1290868794247324490680064230309720940082/100000000000000000000000000000000000:ℚ) 13 84810989656395905320666046770018046762 84810989656395905320666113821901985599
    FearlessGridWitness.S log_receipt_node_478
  have hE := exp_actual_node_478
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_479_value :
    gridNode 479 = (((1316686170132270980493665514915915358883/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 479
       (certifiedNodeIntegers.getD 617 0) =
       1316686170132270980493665514915915358883 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_479 :
    (85344390549084625622716589574453139381:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 479))^3 ∧
    (Real.log (gridNode 479))^3 ≤
        (85344390549084625622716656907182457714:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((364611975035561183855675008711031/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 479) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 479) ≤
        (((364612455115422234979371899925159/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_479_value]
  have hL := validLogNode_sound (1316686170132270980493665514915915358883/100000000000000000000000000000000000:ℚ) 13 85344390549084625622716589574453139381 85344390549084625622716656907182457714
    FearlessGridWitness.S log_receipt_node_479
  have hE := exp_actual_node_479
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

#print axioms real_node_pair_472
#print axioms real_node_pair_473
#print axioms real_node_pair_474
#print axioms real_node_pair_475
#print axioms real_node_pair_476
#print axioms real_node_pair_477
#print axioms real_node_pair_478
#print axioms real_node_pair_479
end GPT6WitnessBridge
