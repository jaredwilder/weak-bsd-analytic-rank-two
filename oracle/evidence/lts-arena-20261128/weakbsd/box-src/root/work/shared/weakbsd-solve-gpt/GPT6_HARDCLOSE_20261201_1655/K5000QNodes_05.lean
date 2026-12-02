import K5000Grid128
import RealNodePair_007
import RealNodePair_008
import RealNodePair_009
/-! All actual exp(-C*t) q brackets for eight original E2605
grid nodes, not just numerical approximations. Replays pinned
individual REAL certificate theorem; outputs exact ℝ inequality.
-/
namespace GPT6HardClose
open GPT6WitnessBridge FearlessSeriesBracket
set_option maxHeartbeats 1000000000
set_option maxRecDepth 20000


theorem k5_real_q_node_040 :
    ((99868259049015003584769796247451901:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 40) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 40) ≤
      ((99868259079892157994737045388134918:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 40 = 57 := by decide
  change ((99868259049015003584769796247451901:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 40)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 40)) ≤
      ((99868259079892157994737045388134918:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_057).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_040

theorem k5_real_q_node_041 :
    ((99862940363616443106397449931955643:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 41) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 41) ≤
      ((99862940395739323694870251083555938:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 41 = 59 := by decide
  change ((99862940363616443106397449931955643:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 41)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 41)) ≤
      ((99862940395739323694870251083555938:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_059).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_041

theorem k5_real_q_node_042 :
    ((99857407103981428301252713767489406:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 42) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 42) ≤
      ((99857407137400221476603969149950145:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 42 = 61 := by decide
  change ((99857407103981428301252713767489406:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 42)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 42)) ≤
      ((99857407137400221476603969149950145:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_061).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_042

theorem k5_real_q_node_043 :
    ((99851650626076294570094402528451394:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 43) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 43) ≤
      ((99851650660843202667181687398232383:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 43 = 63 := by decide
  change ((99851650626076294570094402528451394:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 43)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 43)) ≤
      ((99851650660843202667181687398232383:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_063).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_043

theorem k5_real_q_node_044 :
    ((99845661938687614946062287605616081:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 44) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 44) ≤
      ((99845661974856936714680619282879179:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 44 = 65 := by decide
  change ((99845661938687614946062287605616081:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 44)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 44)) ≤
      ((99845661974856936714680619282879179:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_065).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_044

theorem k5_real_q_node_045 :
    ((99836222954518300776240226444119629:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 45) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 45) ≤
      ((99836222992897845810133340972073607:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 45 = 68 := by decide
  change ((99836222954518300776240226444119629:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 45)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 45)) ≤
      ((99836222992897845810133340972073607:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_068).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_045

theorem k5_real_q_node_046 :
    ((99826207204922800545546679675864454:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 46) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 46) ≤
      ((99826207245647394797840088431747361:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 46 = 71 := by decide
  change ((99826207204922800545546679675864454:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 46)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 46)) ≤
      ((99826207245647394797840088431747361:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_071).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_046

theorem k5_real_q_node_047 :
    ((99815579510256551576292808192298850:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 47) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 47) ≤
      ((99815579553469215798931568423269700:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 47 = 74 := by decide
  change ((99815579510256551576292808192298850:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 47)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 47)) ≤
      ((99815579553469215798931568423269700:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_074).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_047
end GPT6HardClose
