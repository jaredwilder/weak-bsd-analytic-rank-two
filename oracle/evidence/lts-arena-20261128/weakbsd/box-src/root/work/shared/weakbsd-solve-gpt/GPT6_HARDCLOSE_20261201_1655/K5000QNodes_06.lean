import K5000Grid128
import RealNodePair_009
import RealNodePair_010
import RealNodePair_011
import RealNodePair_012
import RealNodePair_013
import RealNodePair_014
import RealNodePair_015
import RealNodePair_016
/-! All actual exp(-C*t) q brackets for eight original E2605
grid nodes, not just numerical approximations. Replays pinned
individual REAL certificate theorem; outputs exact ℝ inequality.
-/
namespace GPT6HardClose
open GPT6WitnessBridge FearlessSeriesBracket
set_option maxHeartbeats 1000000000
set_option maxRecDepth 20000


theorem k5_real_q_node_048 :
    ((99800392513003150079725369166398531:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 48) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 48) ≤
      ((99800392559770810745401163461320933:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 48 = 78 := by decide
  change ((99800392513003150079725369166398531:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 48)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 48)) ≤
      ((99800392559770810745401163461320933:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_078).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_048

theorem k5_real_q_node_049 :
    ((99779640111692859364190424286000599:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 49) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 49) ≤
      ((99779640163317398725388484503609940:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 49 = 83 := by decide
  change ((99779640111692859364190424286000599:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 49)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 49)) ≤
      ((99779640163317398725388484503609940:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_083).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_049

theorem k5_real_q_node_050 :
    ((99746917247799375422690570727051785:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 50) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 50) ≤
      ((99746917307080296254530749196716052:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 50 = 90 := by decide
  change ((99746917247799375422690570727051785:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 50)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 50)) ≤
      ((99746917307080296254530749196716052:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_090).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_050

theorem k5_real_q_node_051 :
    ((99703537675866657829171790761540761:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 51) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 51) ≤
      ((99703537745293498222383951976830526:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 51 = 98 := by decide
  change ((99703537675866657829171790761540761:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 51)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 51)) ≤
      ((99703537745293498222383951976830526:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_098).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_051

theorem k5_real_q_node_052 :
    ((99645802620437538157363359018594485:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 52) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 52) ≤
      ((99645802703360993099221295733878146:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 52 = 107 := by decide
  change ((99645802620437538157363359018594485:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 52)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 52)) ≤
      ((99645802703360993099221295733878146:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_107).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_052

theorem k5_real_q_node_053 :
    ((99585127603397508318473849313246712:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 53) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 53) ≤
      ((99585127700496392009580302255342778:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 53 = 115 := by decide
  change ((99585127603397508318473849313246712:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 53)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 53)) ≤
      ((99585127700496392009580302255342778:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_115).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_053

theorem k5_real_q_node_054 :
    ((99514084151669656816278009176311163:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 54) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 54) ≤
      ((99514084265355314200050438611730794:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 54 = 123 := by decide
  change ((99514084151669656816278009176311163:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 54)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 54)) ≤
      ((99514084265355314200050438611730794:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_123).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_054

theorem k5_real_q_node_055 :
    ((99442037341382054979126196416668788:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 55) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 55) ≤
      ((99442037471876595566151161859963960:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 55 = 130 := by decide
  change ((99442037341382054979126196416668788:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 55)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 55)) ≤
      ((99442037471876595566151161859963960:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_130).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_055
end GPT6HardClose
