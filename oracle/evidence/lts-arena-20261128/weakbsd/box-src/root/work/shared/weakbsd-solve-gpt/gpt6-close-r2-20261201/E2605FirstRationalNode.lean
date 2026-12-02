import RationalLogCore
/-! Genuine first interior 617-grid node: BOTH lower and upper
10^35 fixed-point log^3 original witness inequalities, certified
by computational rational arithmetic inside the Lean kernel. -/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem E2605_first_interior_node_valid :
    ValidLogNode (51/50:ℚ) 0
      776548242562052130918976605928
      776548242562052130918976605929
      FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ, logZQ, logPoly24Q,
      logError24SharpQ, FearlessGridWitness.S, Finset.sum_range_succ]

theorem E2605_first_interior_node_actual_log :
    (776548242562052130918976605928:ℝ)/(FearlessGridWitness.S:ℝ) ≤
      (Real.log ((51:ℝ)/50))^3 ∧
    (Real.log ((51:ℝ)/50))^3 ≤
      (776548242562052130918976605929:ℝ)/(FearlessGridWitness.S:ℝ) := by
  convert validLogNode_sound (51/50:ℚ) 0
    776548242562052130918976605928
    776548242562052130918976605929
    FearlessGridWitness.S E2605_first_interior_node_valid using 1 <;> norm_num

#print axioms E2605_first_interior_node_valid
#print axioms E2605_first_interior_node_actual_log
end GPT6WitnessBridge
