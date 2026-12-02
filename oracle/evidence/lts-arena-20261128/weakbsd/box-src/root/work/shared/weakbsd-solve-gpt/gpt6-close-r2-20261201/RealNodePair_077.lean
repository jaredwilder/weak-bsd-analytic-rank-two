import GridOriginalIndex
import LogReceipt_077
import ExpReceipt_077
/-! Exact original E2605 signed heat-kernel endpoint data:
    block 77, nodes 616 through 617.
    True real log-cube + true exp(-C*t) on the ACTUAL gridNode i.
    All numeric data are checked against the original 617 rows.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem real_grid_node_616_value :
    gridNode 616 = (((19847499758920141290052405962632946514639/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 616
       (certifiedNodeIntegers.getD 617 0) =
       19847499758920141290052405962632946514639 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_616 :
    (181514188196649648888234426266045744154:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 616))^3 ∧
    (Real.log (gridNode 616))^3 ≤
        (181514188196649648888234571886434017914:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((0/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 616) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 616) ≤
        (((1/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_616_value]
  have hL := validLogNode_sound (19847499758920141290052405962632946514639/100000000000000000000000000000000000:ℚ) 17 181514188196649648888234426266045744154 181514188196649648888234571886434017914
    FearlessGridWitness.S log_receipt_node_616
  have hE := exp_actual_node_616
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_617_value :
    gridNode 617 = (((20244449754098544115853454081885605444931/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 617
       (certifiedNodeIntegers.getD 617 0) =
       20244449754098544115853454081885605444931 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_617 :
    (0:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 617))^3 ∧
    (Real.log (gridNode 617))^3 ≤
        (182399621704139024282794614637414205713:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((0/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 617) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 617) ≤
        (((1/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_617_value]
  have hL := validLogNode_sound (20244449754098544115853454081885605444931/100000000000000000000000000000000000:ℚ) 17 0 182399621704139024282794614637414205713
    FearlessGridWitness.S log_receipt_node_617
  have hE := exp_actual_node_617
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

#print axioms real_node_pair_616
#print axioms real_node_pair_617
end GPT6WitnessBridge
