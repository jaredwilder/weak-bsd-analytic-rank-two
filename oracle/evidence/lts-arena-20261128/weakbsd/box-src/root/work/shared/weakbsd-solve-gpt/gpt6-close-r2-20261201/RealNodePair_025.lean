import GridOriginalIndex
import LogReceipt_025
import ExpReceipt_025
/-! Exact original E2605 signed heat-kernel endpoint data:
    block 25, nodes 200 through 207.
    True real log-cube + true exp(-C*t) on the ACTUAL gridNode i.
    All numeric data are checked against the original 617 rows.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem real_grid_node_200_value :
    gridNode 200 = (((5248489737870863468339169441650317259/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 200
       (certifiedNodeIntegers.getD 617 0) =
       5248489737870863468339169441650317259 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_200 :
    (6212385940496417047351808354521044598:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 200))^3 ∧
    (Real.log (gridNode 200))^3 ≤
        (6212385940496417047351812869355684444:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((97787001034550061499189114788928112/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 200) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 200) ≤
        (((97787001547784134273044502721042818/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_200_value]
  have hL := validLogNode_sound (5248489737870863468339169441650317259/100000000000000000000000000000000000:ℚ) 5 6212385940496417047351808354521044598 6212385940496417047351812869355684444
    FearlessGridWitness.S log_receipt_node_200
  have hE := exp_actual_node_200
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_201_value :
    gridNode 201 = (((5353459532628280737705952830483323604/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 201
       (certifiedNodeIntegers.getD 617 0) =
       5353459532628280737705952830483323604 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_201 :
    (6306038435097643096392767807130471005:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 201))^3 ∧
    (Real.log (gridNode 201))^3 ≤
        (6306038435097643096392772367227105359:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((97743244237675360244734341660832262/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 201) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 201) ≤
        (((97743244760939864259569442382363582/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_201_value]
  have hL := validLogNode_sound (5353459532628280737705952830483323604/100000000000000000000000000000000000:ℚ) 5 6306038435097643096392767807130471005 6306038435097643096392772367227105359
    FearlessGridWitness.S log_receipt_node_201
  have hE := exp_actual_node_201
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_202_value :
    gridNode 202 = (((5460528723280846352460071887092990076/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 202
       (certifiedNodeIntegers.getD 617 0) =
       5460528723280846352460071887092990076 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_202 :
    (6400627446879398980303615545298227029:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 202))^3 ∧
    (Real.log (gridNode 202))^3 ≤
        (6400627446879398980303620150886383774:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((97698632475990376968757859558093428/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 202) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 202) ≤
        (((97698633009476567285720556962939445/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_202_value]
  have hL := validLogNode_sound (5460528723280846352460071887092990076/100000000000000000000000000000000000:ℚ) 5 6400627446879398980303615545298227029 6400627446879398980303620150886383774
    FearlessGridWitness.S log_receipt_node_202
  have hE := exp_actual_node_202
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_203_value :
    gridNode 203 = (((5569739297746463279509273324834849877/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 203
       (certifiedNodeIntegers.getD 617 0) =
       5569739297746463279509273324834849877 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_203 :
    (6496157635131140071397137082867410082:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 203))^3 ∧
    (Real.log (gridNode 203))^3 ≤
        (6496157635131140071397141734193208726:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((97653149455532804370464473373807133/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 203) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 203) ≤
        (((97653149999435389956351979281317397/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_203_value]
  have hL := validLogNode_sound (5569739297746463279509273324834849877/100000000000000000000000000000000000:ℚ) 5 6496157635131140071397137082867410082 6496157635131140071397141734193208726
    FearlessGridWitness.S log_receipt_node_203
  have hE := exp_actual_node_203
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_204_value :
    gridNode 204 = (((5681134083701392545099458791331546874/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 204
       (certifiedNodeIntegers.getD 617 0) =
       5681134083701392545099458791331546874 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_204 :
    (6592633659142321741986117933615617341:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 204))^3 ∧
    (Real.log (gridNode 204))^3 ≤
        (6592633659142321741986122631007501409:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((97606778588414915064872929817511434/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 204) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 204) ≤
        (((97606779142932113278955475486078185/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_204_value]
  have hL := validLogNode_sound (5681134083701392545099458791331546874/100000000000000000000000000000000000:ℚ) 5 6592633659142321741986117933615617341 6592633659142321741986122631007501409
    FearlessGridWitness.S log_receipt_node_204
  have hE := exp_actual_node_204
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_205_value :
    gridNode 205 = (((5794756765375420396001447967158177811/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 205
       (certifiedNodeIntegers.getD 617 0) =
       5794756765375420396001447967158177811 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_205 :
    (6690060178202399364383343611019840173:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 205))^3 ∧
    (Real.log (gridNode 205))^3 ≤
        (6690060178202399364383348355190328876:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((97559502988200769314881845972062671/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 205) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 205) ≤
        (((97559503553534360920407122126310300/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_205_value]
  have hL := validLogNode_sound (5794756765375420396001447967158177811/100000000000000000000000000000000000:ℚ) 5 6690060178202399364383343611019840173 6690060178202399364383348355190328876
    FearlessGridWitness.S log_receipt_node_205
  have hE := exp_actual_node_205
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_206_value :
    gridNode 206 = (((5910651900682928803921476926501341367/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 206
       (certifiedNodeIntegers.getD 617 0) =
       5910651900682928803921476926501341367 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_206 :
    (6788441851600828310901599627255004705:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 206))^3 ∧
    (Real.log (gridNode 206))^3 ≤
        (6788441851600828310901604420608083811:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((97511305465239573610130778497157756/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 206) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 206) ≤
        (((97511306041594958299640750735257981/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_206_value]
  have hL := validLogNode_sound (5910651900682928803921476926501341367/100000000000000000000000000000000000:ℚ) 5 6788441851600828310901599627255004705 6788441851600828310901604420608083811
    FearlessGridWitness.S log_receipt_node_206
  have hE := exp_actual_node_206
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_207_value :
    gridNode 207 = (((6028864938696587379999906465031368194/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 207
       (certifiedNodeIntegers.getD 617 0) =
       6028864938696587379999906465031368194 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_207 :
    (6887783338627063953853671489154148500:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 207))^3 ∧
    (Real.log (gridNode 207))^3 ≤
        (6887783338627063953853676341150554846:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((97462168521956149363421264966601180/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 207) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 207) ≤
        (((97462169109542401786019969722645288/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_207_value]
  have hL := validLogNode_sound (6028864938696587379999906465031368194/100000000000000000000000000000000000:ℚ) 5 6887783338627063953853671489154148500 6887783338627063953853676341150554846
    FearlessGridWitness.S log_receipt_node_207
  have hE := exp_actual_node_207
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

#print axioms real_node_pair_200
#print axioms real_node_pair_201
#print axioms real_node_pair_202
#print axioms real_node_pair_203
#print axioms real_node_pair_204
#print axioms real_node_pair_205
#print axioms real_node_pair_206
#print axioms real_node_pair_207
end GPT6WitnessBridge
