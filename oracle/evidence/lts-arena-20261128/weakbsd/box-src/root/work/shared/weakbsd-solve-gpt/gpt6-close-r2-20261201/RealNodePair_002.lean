import GridOriginalIndex
import LogReceipt_002
import ExpReceipt_002
/-! Exact original E2605 signed heat-kernel endpoint data:
    block 2, nodes 16 through 23.
    True real log-cube + true exp(-C*t) on the ACTUAL gridNode i.
    All numeric data are checked against the original 617 rows.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem real_grid_node_016_value :
    gridNode 16 = (((137278570509061218398719233294336000/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 16
       (certifiedNodeIntegers.getD 617 0) =
       137278570509061218398719233294336000 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_016 :
    (3180741601534165528244128177884227:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 16))^3 ∧
    (Real.log (gridNode 16))^3 ≤
        (3180741601534165528244128177884229:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99941484235350197519665259337072186/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 16) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 16) ≤
        (((99941484249070021610989730554637998/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_016_value]
  have hL := validLogNode_sound (137278570509061218398719233294336000/100000000000000000000000000000000000:ℚ) 0 3180741601534165528244128177884227 3180741601534165528244128177884229
    FearlessGridWitness.S log_receipt_node_016
  have hE := exp_actual_node_016
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_017_value :
    gridNode 17 = (((140024141919242442766693617960222720/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 17
       (certifiedNodeIntegers.getD 617 0) =
       140024141919242442766693617960222720 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_017 :
    (3815181515707362119204932064928030:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 17))^3 ∧
    (Real.log (gridNode 17))^3 ≤
        (3815181515707362119204932064928031:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99940314269381642619553924125290752/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 17) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 17) ≤
        (((99940314283375699369243262748269560/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_017_value]
  have hL := validLogNode_sound (140024141919242442766693617960222720/100000000000000000000000000000000000:ℚ) 0 3815181515707362119204932064928030 3815181515707362119204932064928031
    FearlessGridWitness.S log_receipt_node_017
  have hE := exp_actual_node_017
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_018_value :
    gridNode 18 = (((142824624757627291622027490319427174/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 18
       (certifiedNodeIntegers.getD 617 0) =
       142824624757627291622027490319427174 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_018 :
    (4528829350621888027519471565776566:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 18))^3 ∧
    (Real.log (gridNode 18))^3 ≤
        (4528829350621888027519471565776568:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99939120918203559430085946836128659/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 18) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 18) ≤
        (((99939120932477326874854833215101327/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_018_value]
  have hL := validLogNode_sound (142824624757627291622027490319427174/100000000000000000000000000000000000:ℚ) 0 4528829350621888027519471565776566 4528829350621888027519471565776568
    FearlessGridWitness.S log_receipt_node_018
  have hE := exp_actual_node_018
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_019_value :
    gridNode 19 = (((145681117252779837454468040125815717/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 19
       (certifiedNodeIntegers.getD 617 0) =
       145681117252779837454468040125815717 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_019 :
    (5326344395733115565973260540065409:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 19))^3 ∧
    (Real.log (gridNode 19))^3 ≤
        (5326344395733115565973260540065411:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99937903714681619724889366751995063/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 19) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 19) ≤
        (((99937903729240685195005411931319365/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_019_value]
  have hL := validLogNode_sound (145681117252779837454468040125815717/100000000000000000000000000000000000:ℚ) 0 5326344395733115565973260540065409 5326344395733115565973260540065411
    FearlessGridWitness.S log_receipt_node_019
  have hE := exp_actual_node_019
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_020_value :
    gridNode 20 = (((148594739597835434203557400928332031/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 20
       (certifiedNodeIntegers.getD 617 0) =
       148594739597835434203557400928332031 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_020 :
    (6212385940496417047351812847430132:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 20))^3 ∧
    (Real.log (gridNode 20))^3 ≤
        (6212385940496417047351812847430134:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99936662182361820423443460607836378/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 20) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 20) ≤
        (((99936662197211882717811684115663658/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_020_value]
  have hL := validLogNode_sound (148594739597835434203557400928332031/100000000000000000000000000000000000:ℚ) 0 6212385940496417047351812847430132 6212385940496417047351812847430134
    FearlessGridWitness.S log_receipt_node_020
  have hE := exp_actual_node_020
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_021_value :
    gridNode 21 = (((151566634389792142887628548946898671/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 21
       (certifiedNodeIntegers.getD 617 0) =
       151566634389792142887628548946898671 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_021 :
    (7191613274367164784440642347506306:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 21))^3 ∧
    (Real.log (gridNode 21))^3 ≤
        (7191613274367164784440642347506308:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99935395835285019110632414650157988/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 21) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 21) ≤
        (((99935395850431890714946095695612427/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_021_value]
  have hL := validLogNode_sound (151566634389792142887628548946898671/100000000000000000000000000000000000:ℚ) 0 7191613274367164784440642347506306 7191613274367164784440642347506308
    FearlessGridWitness.S log_receipt_node_021
  have hE := exp_actual_node_021
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_022_value :
    gridNode 22 = (((154597967077587985745381119925836644/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 22
       (certifiedNodeIntegers.getD 617 0) =
       154597967077587985745381119925836644 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_022 :
    (8268685686800731090025262899929501:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 22))^3 ∧
    (Real.log (gridNode 22))^3 ≤
        (8268685686800731090025262899929508:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99934104177797797758796667979316930/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 22) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 22) ≤
        (((99934104193247407107598338999031506/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_022_value]
  have hL := validLogNode_sound (154597967077587985745381119925836644/100000000000000000000000000000000000:ℚ) 0 8268685686800731090025262899929501 8268685686800731090025262899929508
    FearlessGridWitness.S log_receipt_node_022
  have hE := exp_actual_node_022
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_023_value :
    gridNode 23 = (((157689926419139745460288742324353376/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 23
       (certifiedNodeIntegers.getD 617 0) =
       157689926419139745460288742324353376 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_023 :
    (9448262467252488276891188364335264:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 23))^3 ∧
    (Real.log (gridNode 23))^3 ≤
        (9448262467252488276891188364335304:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99932786704359582728555792052847456/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 23) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 23) ≤
        (((99932786720117976512068311291177205/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_023_value]
  have hL := validLogNode_sound (157689926419139745460288742324353376/100000000000000000000000000000000000:ℚ) 0 9448262467252488276891188364335264 9448262467252488276891188364335304
    FearlessGridWitness.S log_receipt_node_023
  have hE := exp_actual_node_023
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

#print axioms real_node_pair_016
#print axioms real_node_pair_017
#print axioms real_node_pair_018
#print axioms real_node_pair_019
#print axioms real_node_pair_020
#print axioms real_node_pair_021
#print axioms real_node_pair_022
#print axioms real_node_pair_023
end GPT6WitnessBridge
