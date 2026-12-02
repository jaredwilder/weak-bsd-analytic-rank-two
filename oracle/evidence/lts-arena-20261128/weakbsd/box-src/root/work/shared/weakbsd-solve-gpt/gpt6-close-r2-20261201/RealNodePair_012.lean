import GridOriginalIndex
import LogReceipt_012
import ExpReceipt_012
/-! Exact original E2605 signed heat-kernel endpoint data:
    block 12, nodes 96 through 103.
    True real log-cube + true exp(-C*t) on the ACTUAL gridNode i.
    All numeric data are checked against the original 617 rows.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem real_grid_node_096_value :
    gridNode 96 = (((669293317952816150173857379850195153/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 96
       (certifiedNodeIntegers.getD 617 0) =
       669293317952816150173857379850195153 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_096 :
    (687040185931379754100731272356291742:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 96))^3 ∧
    (Real.log (gridNode 96))^3 ≤
        (687040185931379754100731688443652557:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99715033250634995478012620121776273/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 96) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 96) ≤
        (((99715033317373600954439354042803058/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_096_value]
  have hL := validLogNode_sound (669293317952816150173857379850195153/100000000000000000000000000000000000:ℚ) 2 687040185931379754100731272356291742 687040185931379754100731688443652557
    FearlessGridWitness.S log_receipt_node_096
  have hE := exp_actual_node_096
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_097_value :
    gridNode 97 = (((682679184311872473177334527447199056/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 97
       (certifiedNodeIntegers.getD 617 0) =
       682679184311872473177334527447199056 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_097 :
    (708734614183835804482214713123742325:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 97))^3 ∧
    (Real.log (gridNode 97))^3 ≤
        (708734614183835804482215137925803919:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99709342206386100255054057635652594/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 97) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 97) ≤
        (((99709342274455592684017892080826361/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_097_value]
  have hL := validLogNode_sound (682679184311872473177334527447199056/100000000000000000000000000000000000:ℚ) 2 708734614183835804482214713123742325 708734614183835804482215137925803919
    FearlessGridWitness.S log_receipt_node_097
  have hE := exp_actual_node_097
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_098_value :
    gridNode 98 = (((696332767998109922640881217996143037/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 98
       (certifiedNodeIntegers.getD 617 0) =
       696332767998109922640881217996143037 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_098 :
    (730880993513462969203892998181163027:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 98))^3 ∧
    (Real.log (gridNode 98))^3 ≤
        (730880993513462969203893431793059671:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99703537675866657829171790761540761/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 98) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 98) ≤
        (((99703537745293498222383951976830526/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_098_value]
  have hL := validLogNode_sound (696332767998109922640881217996143037/100000000000000000000000000000000000:ℚ) 2 730880993513462969203892998181163027 730880993513462969203893431793059671
    FearlessGridWitness.S log_receipt_node_098
  have hE := exp_actual_node_098
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_099_value :
    gridNode 99 = (((710259423358072121093698842356065897/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 99
       (certifiedNodeIntegers.getD 617 0) =
       710259423358072121093698842356065897 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_099 :
    (753483983209716620578551641368463227:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 99))^3 ∧
    (Real.log (gridNode 99))^3 ≤
        (753483983209716620578552083905124062:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99697617402849411227856000895569392/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 99) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 99) ≤
        (((99697617473660583499724670791168910/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_099_value]
  have hL := validLogNode_sound (710259423358072121093698842356065897/100000000000000000000000000000000000:ℚ) 2 753483983209716620578551641368463227 753483983209716620578552083905124062
    FearlessGridWitness.S log_receipt_node_099
  have hE := exp_actual_node_099
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_100_value :
    gridNode 100 = (((724464611825233563515572819203187214/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 100
       (certifiedNodeIntegers.getD 617 0) =
       724464611825233563515572819203187214 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_100 :
    (776548242562052130918976156452317396:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 100))^3 ∧
    (Real.log (gridNode 100))^3 ≤
        (776548242562052130918976608121980394:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99691579086526644397825890217828268/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 100) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 100) ≤
        (((99691579158749665569152499550409999/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_100_value]
  have hL := validLogNode_sound (724464611825233563515572819203187214/100000000000000000000000000000000000:ℚ) 2 776548242562052130918976156452317396 776548242562052130918976608121980394
    FearlessGridWitness.S log_receipt_node_100
  have hE := exp_actual_node_100
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_101_value :
    gridNode 101 = (((738953904061738234785884275587250958/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 101
       (certifiedNodeIntegers.getD 617 0) =
       738953904061738234785884275587250958 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_101 :
    (800078430859924872537952056878877405:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 101))^3 ∧
    (Real.log (gridNode 101))^3 ≤
        (800078430859924872537952518304922412:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99685420380640478345520254406480522/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 101) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 101) ≤
        (((99685420454303408941046858859264368/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_101_value]
  have hL := validLogNode_sound (738953904061738234785884275587250958/100000000000000000000000000000000000:ℚ) 2 800078430859924872537952056878877405 800078430859924872537952518304922412
    FearlessGridWitness.S log_receipt_node_101
  have hE := exp_actual_node_101
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_102_value :
    gridNode 102 = (((753732982142972999481601961098995977/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 102
       (certifiedNodeIntegers.getD 617 0) =
       753732982142972999481601961098995977 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_102 :
    (824079207392790217748264854765759233:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 102))^3 ∧
    (Real.log (gridNode 102))^3 ≤
        (824079207392790217748265328321059670:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99679138892596653547199635727953763/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 102) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 102) ≤
        (((99679138967728108190474642279473835/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_102_value]
  have hL := validLogNode_sound (753732982142972999481601961098995977/100000000000000000000000000000000000:ℚ) 2 824079207392790217748264854765759233 824079207392790217748265328321059670
    FearlessGridWitness.S log_receipt_node_102
  have hE := exp_actual_node_102
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_103_value :
    gridNode 103 = (((768807641785832459471234000320975896/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 103
       (certifiedNodeIntegers.getD 617 0) =
       768807641785832459471234000320975896 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_103 :
    (848555231450103538862700056998587617:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 103))^3 ∧
    (Real.log (gridNode 103))^3 ≤
        (848555231450103538862700552061977911:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99672732182561503637485926151104410/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 103) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 103) ≤
        (((99672732259190661846568426576897497/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_103_value]
  have hL := validLogNode_sound (768807641785832459471234000320975896/100000000000000000000000000000000000:ℚ) 2 848555231450103538862700056998587617 848555231450103538862700552061977911
    FearlessGridWitness.S log_receipt_node_103
  have hE := exp_actual_node_103
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

#print axioms real_node_pair_096
#print axioms real_node_pair_097
#print axioms real_node_pair_098
#print axioms real_node_pair_099
#print axioms real_node_pair_100
#print axioms real_node_pair_101
#print axioms real_node_pair_102
#print axioms real_node_pair_103
end GPT6WitnessBridge
