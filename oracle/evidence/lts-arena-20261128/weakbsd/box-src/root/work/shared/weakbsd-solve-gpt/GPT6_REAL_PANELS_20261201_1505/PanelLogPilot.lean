import RealNodePair_000
import E2605OriginalWitnessReduction
/-! Prototype: true original row-0 logs, imported from completely verified
original endpoint numbers with direct `by decide` table consistency. -/
namespace GPT6RealPanelLog
open GPT6WitnessBridge FearlessGridWitness
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem orig_l0 : (witnessRow 0).l = 0 := by decide
private theorem orig_u0 : (witnessRow 0).u =
  776548242562052130918976605929 := by decide

theorem original_row0_log_cube_bounds :
  ((witnessRow 0).l:ℝ)/(FearlessGridWitness.S:ℝ) ≤
     (Real.log (gridNode 0))^3 ∧
  (Real.log (gridNode 1))^3 ≤
    ((witnessRow 0).u:ℝ)/(FearlessGridWitness.S:ℝ) := by
  constructor
  · simpa only [orig_l0, Int.cast_zero] using (real_node_pair_000).1
  · simpa only [orig_u0, Int.cast_ofNat] using (real_node_pair_001).2.1

#print axioms original_row0_log_cube_bounds
end GPT6RealPanelLog
