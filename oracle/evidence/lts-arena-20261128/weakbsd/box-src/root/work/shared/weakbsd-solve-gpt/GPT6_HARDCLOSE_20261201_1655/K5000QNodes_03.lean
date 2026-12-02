import K5000Grid128
import RealNodePair_004
import RealNodePair_005
/-! All actual exp(-C*t) q brackets for eight original E2605
grid nodes, not just numerical approximations. Replays pinned
individual REAL certificate theorem; outputs exact ℝ inequality.
-/
namespace GPT6HardClose
open GPT6WitnessBridge FearlessSeriesBracket
set_option maxHeartbeats 1000000000
set_option maxRecDepth 20000


theorem k5_real_q_node_024 :
    ((99913061015696356643890067425889513:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 24) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 24) ≤
      ((99913061036077495509750221441763397:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 24 = 36 := by decide
  change ((99913061015696356643890067425889513:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 24)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 24)) ≤
      ((99913061036077495509750221441763397:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_036).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_024

theorem k5_real_q_node_025 :
    ((99911323007184803089743916189043937:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 25) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 25) ≤
      ((99911323027973203108123911592656584:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 25 = 37 := by decide
  change ((99911323007184803089743916189043937:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 25)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 25)) ≤
      ((99911323027973203108123911592656584:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_037).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_025

theorem k5_real_q_node_026 :
    ((99909550269649072203831825291961681:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 26) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 26) ≤
      ((99909550290852863994750367172991258:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 26 = 38 := by decide
  change ((99909550269649072203831825291961681:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 26)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 26)) ≤
      ((99909550290852863994750367172991258:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_038).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_026

theorem k5_real_q_node_027 :
    ((99907742109766405981459846463415207:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 27) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 27) ≤
      ((99907742131393882187778001515470266:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 27 = 39 := by decide
  change ((99907742109766405981459846463415207:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 27)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 27)) ≤
      ((99907742131393882187778001515470266:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_039).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_027

theorem k5_real_q_node_028 :
    ((99905897820398368184289489477778706:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 28) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 28) ≤
      ((99905897842457986688374135934960425:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 28 = 40 := by decide
  change ((99905897820398368184289489477778706:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 28)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 28)) ≤
      ((99905897842457986688374135934960425:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_040).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_028

theorem k5_real_q_node_029 :
    ((99904016680316580010764066171455842:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 29) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 29) ≤
      ((99904016702816967214524873325746453:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 29 = 41 := by decide
  change ((99904016680316580010764066171455842:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 29)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 29)) ≤
      ((99904016702816967214524873325746453:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_041).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_029

theorem k5_real_q_node_030 :
    ((99902097953923053137351596763234462:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 30) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 30) ≤
      ((99902097976873007306880323770863737:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 30 = 42 := by decide
  change ((99902097953923053137351596763234462:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 30)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 30)) ≤
      ((99902097976873007306880323770863737:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_042).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_030

theorem k5_real_q_node_031 :
    ((99900140890965015409325535389762257:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 31) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 31) ≤
      ((99900140914373510085389457822624020:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 31 = 43 := by decide
  change ((99900140890965015409325535389762257:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 31)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 31)) ≤
      ((99900140914373510085389457822624020:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_043).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_031
end GPT6HardClose
