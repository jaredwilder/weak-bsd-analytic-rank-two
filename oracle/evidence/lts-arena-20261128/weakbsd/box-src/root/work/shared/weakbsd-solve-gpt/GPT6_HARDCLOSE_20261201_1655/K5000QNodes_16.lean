import K5000Grid128
import RealNodePair_056
/-! All actual exp(-C*t) q brackets for eight original E2605
grid nodes, not just numerical approximations. Replays pinned
individual REAL certificate theorem; outputs exact ℝ inequality.
-/
namespace GPT6HardClose
open GPT6WitnessBridge FearlessSeriesBracket
set_option maxHeartbeats 1000000000
set_option maxRecDepth 20000


theorem k5_real_q_node_128 :
    ((4790168788840952962877744492292457:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 128) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 128) ≤
      ((4790172202561143504159696646694407:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 128 = 448 := by decide
  change ((4790168788840952962877744492292457:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 128)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 128)) ≤
      ((4790172202561143504159696646694407:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_448).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_128
end GPT6HardClose
