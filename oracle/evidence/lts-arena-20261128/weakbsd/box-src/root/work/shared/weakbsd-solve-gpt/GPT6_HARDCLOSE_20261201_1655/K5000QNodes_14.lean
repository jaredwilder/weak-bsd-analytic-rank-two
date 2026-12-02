import K5000Grid128
import RealNodePair_050
import RealNodePair_051
import RealNodePair_052
/-! All actual exp(-C*t) q brackets for eight original E2605
grid nodes, not just numerical approximations. Replays pinned
individual REAL certificate theorem; outputs exact ℝ inequality.
-/
namespace GPT6HardClose
open GPT6WitnessBridge FearlessSeriesBracket
set_option maxHeartbeats 1000000000
set_option maxRecDepth 20000


theorem k5_real_q_node_112 :
    ((30896263513986552432150102676986237:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 112) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 112) ≤
      ((30896272024871607461291018823664045:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 112 = 400 := by decide
  change ((30896263513986552432150102676986237:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 112)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 112)) ≤
      ((30896272024871607461291018823664045:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_400).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_112

theorem k5_real_q_node_113 :
    ((28753063573402513557771589114725904:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 113) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 113) ≤
      ((28753071978706177644038538486553318:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 113 = 403 := by decide
  change ((28753063573402513557771589114725904:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 113)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 113)) ≤
      ((28753071978706177644038538486553318:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_403).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_113

theorem k5_real_q_node_114 :
    ((26641045390171313599880435180722458:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 114) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 114) ≤
      ((26641053654756589486013333414519793:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 114 = 406 := by decide
  change ((26641045390171313599880435180722458:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 114)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 114)) ≤
      ((26641053654756589486013333414519793:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_406).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_114

theorem k5_real_q_node_115 :
    ((24569165408197319777623581659117141:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 115) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 115) ≤
      ((24569173496562040855521328120603560:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 115 = 409 := by decide
  change ((24569165408197319777623581659117141:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 115)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 115)) ≤
      ((24569173496562040855521328120603560:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_409).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_115

theorem k5_real_q_node_116 :
    ((22546411025241693751781656441806363:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 116) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 116) ≤
      ((22546418902013460834543626960610377:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 116 = 412 := by decide
  change ((22546411025241693751781656441806363:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 116)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 116)) ≤
      ((22546418902013460834543626960610377:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_412).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_116

theorem k5_real_q_node_117 :
    ((20581668680165427960030997727909686:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 117) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 117) ≤
      ((20581676310646939981331071573008106:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 117 = 415 := by decide
  change ((20581668680165427960030997727909686:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 117)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 117)) ≤
      ((20581676310646939981331071573008106:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_415).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_117

theorem k5_real_q_node_118 :
    ((18683580270702620373072680402263814:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 118) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 118) ≤
      ((18683587621458232364955673936102914:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 118 = 418 := by decide
  change ((18683580270702620373072680402263814:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 118)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 118)) ≤
      ((18683587621458232364955673936102914:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_418).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_118

theorem k5_real_q_node_119 :
    ((16860390622917767150163342978736390:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 119) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 119) ≤
      ((16860397662388936775425961001574411:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 119 = 421 := by decide
  change ((16860390622917767150163342978736390:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 119)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 119)) ≤
      ((16860397662388936775425961001574411:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_421).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_119
end GPT6HardClose
