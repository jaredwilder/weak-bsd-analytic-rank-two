import GridOriginalIndex
import LogReceipt_004
import ExpReceipt_004
/-! Exact original E2605 signed heat-kernel endpoint data:
    block 4, nodes 32 through 39.
    True real log-cube + true exp(-C*t) on the ACTUAL gridNode i.
    All numeric data are checked against the original 617 rows.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem real_grid_node_032_value :
    gridNode 32 = (((188454059210112924676110564338741908/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 32
       (certifiedNodeIntegers.getD 617 0) =
       188454059210112924676110564338741908 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_032 :
    (25445932812273324225953025044417224:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 32))^3 ∧
    (Real.log (gridNode 32))^3 ≤
        (25445932812273324225953025424609342:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99919679157324451471208708272212753/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 32) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 32) ≤
        (((99919679176154720605152937079454218/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_032_value]
  have hL := validLogNode_sound (188454059210112924676110564338741908/100000000000000000000000000000000000:ℚ) 0 25445932812273324225953025044417224 25445932812273324225953025424609342
    FearlessGridWitness.S log_receipt_node_032
  have hE := exp_actual_node_032
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_033_value :
    gridNode 33 = (((192223140394315183169632775625516746/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 33
       (certifiedNodeIntegers.getD 617 0) =
       192223140394315183169632775625516746 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_033 :
    (27906814192952467428835260630501743:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 33))^3 ∧
    (Real.log (gridNode 33))^3 ≤
        (27906814192952467428835262294420363:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99918073398690320742695064037603559/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 33) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 33) ≤
        (((99918073417896886595386975994671112/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_033_value]
  have hL := validLogNode_sound (192223140394315183169632775625516746/100000000000000000000000000000000000:ℚ) 0 27906814192952467428835260630501743 27906814192952467428835262294420363
    FearlessGridWitness.S log_receipt_node_033
  have hE := exp_actual_node_033
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_034_value :
    gridNode 34 = (((196067603202201486833025431138027080/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 34
       (certifiedNodeIntegers.getD 617 0) =
       196067603202201486833025431138027080 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_034 :
    (30521452125658896953639449620192206:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 34))^3 ∧
    (Real.log (gridNode 34))^3 ≤
        (30521452125658896953639456551128282:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99916435551468160640964646633022106/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 34) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 34) ≤
        (((99916435571058536681968762886310009/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_034_value]
  have hL := validLogNode_sound (196067603202201486833025431138027080/100000000000000000000000000000000000:ℚ) 0 30521452125658896953639449620192206 30521452125658896953639456551128282
    FearlessGridWitness.S log_receipt_node_034
  have hE := exp_actual_node_034
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_035_value :
    gridNode 35 = (((199988955266245516569685939760787621/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 35
       (certifiedNodeIntegers.getD 617 0) =
       199988955266245516569685939760787621 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_035 :
    (33294505899847985113151094559727056:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 35))^3 ∧
    (Real.log (gridNode 35))^3 ≤
        (33294505899847985113151122112981755:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99914764974959777132015078224952654/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 35) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 35) ≤
        (((99914764994941626597027818033645221/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_035_value]
  have hL := validLogNode_sound (199988955266245516569685939760787621/100000000000000000000000000000000000:ℚ) 0 33294505899847985113151094559727056 33294505899847985113151122112981755
    FearlessGridWitness.S log_receipt_node_035
  have hE := exp_actual_node_035
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_036_value :
    gridNode 36 = (((203988734371570426901079658556003373/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 36
       (certifiedNodeIntegers.getD 617 0) =
       203988734371570426901079658556003373 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_036 :
    (36230634804975104220155743412162567:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 36))^3 ∧
    (Real.log (gridNode 36))^3 ≤
        (36230634804975104220155772668290105:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99913061015696356643890067425889513/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 36) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 36) ≤
        (((99913061036077495509750221441763397/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_036_value]
  have hL := validLogNode_sound (203988734371570426901079658556003373/100000000000000000000000000000000000:ℚ) 1 36230634804975104220155743412162567 36230634804975104220155772668290105
    FearlessGridWitness.S log_receipt_node_036
  have hE := exp_actual_node_036
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_037_value :
    gridNode 37 = (((208068509059001835439101251727123440/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 37
       (certifiedNodeIntegers.getD 617 0) =
       208068509059001835439101251727123440 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_037 :
    (39334498130495626587438891266148082:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 37))^3 ∧
    (Real.log (gridNode 37))^3 ≤
        (39334498130495626587438922170190210:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99911323007184803089743916189043937/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 37) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 37) ≤
        (((99911323027973203108123911592656584/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_037_value]
  have hL := validLogNode_sound (208068509059001835439101251727123440/100000000000000000000000000000000000:ℚ) 1 39334498130495626587438891266148082 39334498130495626587438922170190210
    FearlessGridWitness.S log_receipt_node_037
  have hE := exp_actual_node_037
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_038_value :
    gridNode 38 = (((212229879240181872147883276761665908/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 38
       (certifiedNodeIntegers.getD 617 0) =
       212229879240181872147883276761665908 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_038 :
    (42610755165864924527786051881720693:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 38))^3 ∧
    (Real.log (gridNode 38))^3 ≤
        (42610755165864924527786084478825758:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99909550269649072203831825291961681/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 38) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 38) ≤
        (((99909550290852863994750367172991258/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_038_value]
  have hL := validLogNode_sound (212229879240181872147883276761665908/100000000000000000000000000000000000:ℚ) 1 42610755165864924527786051881720693 42610755165864924527786084478825758
    FearlessGridWitness.S log_receipt_node_038
  have hE := exp_actual_node_038
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_039_value :
    gridNode 39 = (((216474476824985509590840942296899226/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 39
       (certifiedNodeIntegers.getD 617 0) =
       216474476824985509590840942296899226 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_039 :
    (46064065200538370353982739118515975:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 39))^3 ∧
    (Real.log (gridNode 39))^3 ≤
        (46064065200538370353982773453832321:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99907742109766405981459846463415207/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 39) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 39) ≤
        (((99907742131393882187778001515470266/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_039_value]
  have hL := validLogNode_sound (216474476824985509590840942296899226/100000000000000000000000000000000000:ℚ) 1 46064065200538370353982739118515975 46064065200538370353982773453832321
    FearlessGridWitness.S log_receipt_node_039
  have hE := exp_actual_node_039
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

#print axioms real_node_pair_032
#print axioms real_node_pair_033
#print axioms real_node_pair_034
#print axioms real_node_pair_035
#print axioms real_node_pair_036
#print axioms real_node_pair_037
#print axioms real_node_pair_038
#print axioms real_node_pair_039
end GPT6WitnessBridge
