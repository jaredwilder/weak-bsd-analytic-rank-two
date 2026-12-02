import GridOriginalIndex
import LogReceipt_009
import ExpReceipt_009
/-! Exact original E2605 signed heat-kernel endpoint data:
    block 9, nodes 72 through 79.
    True real log-cube + true exp(-C*t) on the ACTUAL gridNode i.
    All numeric data are checked against the original 617 rows.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem real_grid_node_072_value :
    gridNode 72 = (((416114037505151180888461477114333739/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 72
       (certifiedNodeIntegers.getD 617 0) =
       416114037505151180888461477114333739 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_072 :
    (289845078439800833761245947297300544:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 72))^3 ∧
    (Real.log (gridNode 72))^3 ≤
        (289845078439800833761246181346320826:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99822734431573238323402929832580389/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 72) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 72) ≤
        (((99822734473110879391171540236094331/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_072_value]
  have hL := validLogNode_sound (416114037505151180888461477114333739/100000000000000000000000000000000000:ℚ) 2 289845078439800833761245947297300544 289845078439800833761246181346320826
    FearlessGridWitness.S log_receipt_node_072
  have hE := exp_actual_node_072
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_073_value :
    gridNode 73 = (((424436318255254204506230706656620413/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 73
       (certifiedNodeIntegers.getD 617 0) =
       424436318255254204506230706656620413 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_073 :
    (302090467676761833813707282881473292:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 73))^3 ∧
    (Real.log (gridNode 73))^3 ≤
        (302090467676761833813707523477003593:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99819192327216672638326915645179780/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 73) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 73) ≤
        (((99819192369583563129894903407387050/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_073_value]
  have hL := validLogNode_sound (424436318255254204506230706656620413/100000000000000000000000000000000000:ℚ) 2 302090467676761833813707282881473292 302090467676761833813707523477003593
    FearlessGridWitness.S log_receipt_node_073
  have hE := exp_actual_node_073
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_074_value :
    gridNode 74 = (((432925044620359288596355320789752821/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 74
       (certifiedNodeIntegers.getD 617 0) =
       432925044620359288596355320789752821 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_074 :
    (314675985043965012699511130129184668:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 74))^3 ∧
    (Real.log (gridNode 74))^3 ≤
        (314675985043965012699511377361521677:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99815579510256551576292808192298850/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 74) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 74) ≤
        (((99815579553469215798931568423269700/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_074_value]
  have hL := validLogNode_sound (432925044620359288596355320789752821/100000000000000000000000000000000000:ℚ) 2 314675985043965012699511130129184668 314675985043965012699511377361521677
    FearlessGridWitness.S log_receipt_node_074
  have hE := exp_actual_node_074
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_075_value :
    gridNode 75 = (((441583545512766474368282427205547877/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 75
       (certifiedNodeIntegers.getD 617 0) =
       441583545512766474368282427205547877 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_075 :
    (327606289830865742731443002900070230:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 75))^3 ∧
    (Real.log (gridNode 75))^3 ≤
        (327606289830865742731443256859510639:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99811894571667064049019535634494214/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 75) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 75) ≤
        (((99811894615742354348054189095694616/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_075_value]
  have hL := validLogNode_sound (441583545512766474368282427205547877/100000000000000000000000000000000000:ℚ) 2 327606289830865742731443002900070230 327606289830865742731443256859510639
    FearlessGridWitness.S log_receipt_node_075
  have hE := exp_actual_node_075
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_076_value :
    gridNode 76 = (((450415216423021803855648075749658834/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 76
       (certifiedNodeIntegers.getD 617 0) =
       450415216423021803855648075749658834 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_076 :
    (340886041326919396222288415053765559:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 76))^3 ∧
    (Real.log (gridNode 76))^3 ≤
        (340886041326919396222288675830606056:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99808136074452725362782639372155268/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 76) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 76) ≤
        (((99808136119407828583659904782422005/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_076_value]
  have hL := validLogNode_sound (450415216423021803855648075749658834/100000000000000000000000000000000000:ℚ) 2 340886041326919396222288415053765559 340886041326919396222288675830606056
    FearlessGridWitness.S log_receipt_node_076
  have hE := exp_actual_node_076
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_077_value :
    gridNode 77 = (((459423520751482239932761037264652010/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 77
       (certifiedNodeIntegers.getD 617 0) =
       459423520751482239932761037264652010 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_077 :
    (354519898821581345484832880449906225:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 77))^3 ∧
    (Real.log (gridNode 77))^3 ≤
        (354519898821581345484833148134443501:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99804302553097483545954388283441494/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 77) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 77) ≤
        (((99804302598949927621577427560129704/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_077_value]
  have hL := validLogNode_sound (459423520751482239932761037264652010/100000000000000000000000000000000000:ℚ) 2 354519898821581345484832880449906225 354519898821581345484833148134443501
    FearlessGridWitness.S log_receipt_node_077
  have hE := exp_actual_node_077
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_078_value :
    gridNode 78 = (((468611991166511884731416258009945050/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 78
       (certifiedNodeIntegers.getD 617 0) =
       468611991166511884731416258009945050 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_078 :
    (368512521604306962831861912948127803:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 78))^3 ∧
    (Real.log (gridNode 78))^3 ≤
        (368512521604306962831862187630658549:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99800392513003150079725369166398531/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 78) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 78) ≤
        (((99800392559770810745401163461320933/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_078_value]
  have hL := validLogNode_sound (468611991166511884731416258009945050/100000000000000000000000000000000000:ℚ) 2 368512521604306962831861912948127803 368512521604306962831862187630658549
    FearlessGridWitness.S log_receipt_node_078
  have hE := exp_actual_node_078
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_079_value :
    gridNode 79 = (((477984230989842122426044583170143951/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 79
       (certifiedNodeIntegers.getD 617 0) =
       477984230989842122426044583170143951 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_079 :
    (382868568964551620576161026408065873:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 79))^3 ∧
    (Real.log (gridNode 79))^3 ≤
        (382868568964551620576161308178886778:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99796404429916955279889085019157074/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 79) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 79) ≤
        (((99796404477618062918274403248996671/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_079_value]
  have hL := validLogNode_sound (477984230989842122426044583170143951/100000000000000000000000000000000000:ℚ) 2 382868568964551620576161026408065873 382868568964551620576161308178886778
    FearlessGridWitness.S log_receipt_node_079
  have hE := exp_actual_node_079
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

#print axioms real_node_pair_072
#print axioms real_node_pair_073
#print axioms real_node_pair_074
#print axioms real_node_pair_075
#print axioms real_node_pair_076
#print axioms real_node_pair_077
#print axioms real_node_pair_078
#print axioms real_node_pair_079
end GPT6WitnessBridge
