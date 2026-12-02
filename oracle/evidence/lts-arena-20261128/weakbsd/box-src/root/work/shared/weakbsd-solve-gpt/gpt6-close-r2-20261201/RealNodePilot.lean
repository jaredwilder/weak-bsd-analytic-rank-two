import GridOriginalIndex
import LogReceipt_000
import ExpReceipt_000
/-! Genuine original first grid point: BOTH real cubic logarithm and
  true exp(-C*t) enclosures are combined at gridNode 0. -/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem grid_point0_eq_rational :
    gridNode 0 = (((100000000000000000000000000000000000 /
        100000000000000000000000000000000000 : ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have hi :
      certifiedNodeIntegers.getD 0
       (certifiedNodeIntegers.getD 617 0) =
        100000000000000000000000000000000000 := by decide
  rw [hi]
  norm_num [FearlessGridWitness.S]

theorem real_node_000 :
    (0:ℝ)/(FearlessGridWitness.S:ℝ) ≤
       (Real.log (gridNode 0))^3 ∧
    (Real.log (gridNode 0))^3 ≤
       (0:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99957371048720478553493042014910196/10^35:ℚ):ℝ)) ≤
       FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 0) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 0) ≤
       (((99957371058716215658864876725519763/10^35:ℚ):ℝ)) := by
  rw [grid_point0_eq_rational]
  have hL := validLogNode_sound
       (100000000000000000000000000000000000 /
        100000000000000000000000000000000000 : ℚ)
       0 0 0 FearlessGridWitness.S log_receipt_node_000
  have hE := exp_actual_node_000
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

#print axioms real_node_000
end GPT6WitnessBridge
