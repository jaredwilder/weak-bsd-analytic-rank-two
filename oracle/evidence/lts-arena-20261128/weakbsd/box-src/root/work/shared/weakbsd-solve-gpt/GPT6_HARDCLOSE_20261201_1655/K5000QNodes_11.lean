import K5000Grid128
import RealNodePair_036
import RealNodePair_037
import RealNodePair_038
import RealNodePair_039
import RealNodePair_040
/-! All actual exp(-C*t) q brackets for eight original E2605
grid nodes, not just numerical approximations. Replays pinned
individual REAL certificate theorem; outputs exact ℝ inequality.
-/
namespace GPT6HardClose
open GPT6WitnessBridge FearlessSeriesBracket
set_option maxHeartbeats 1000000000
set_option maxRecDepth 20000


theorem k5_real_q_node_088 :
    ((86836845251220948223052336365368819:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 88) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 88) ≤
      ((86836848125668380806222464833303383:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 88 = 293 := by decide
  change ((86836845251220948223052336365368819:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 88)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 88)) ≤
      ((86836848125668380806222464833303383:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_293).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_088

theorem k5_real_q_node_089 :
    ((85832404448808940760196926957260983:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 89) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 89) ≤
      ((85832407524213825195575479583222904:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 89 = 297 := by decide
  change ((85832404448808940760196926957260983:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 89)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 89)) ≤
      ((85832407524213825195575479583222904:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_297).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_089

theorem k5_real_q_node_090 :
    ((84758255666819544834643274542901730:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 90) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 90) ≤
      ((84758258954077000638944353131774404:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 90 = 301 := by decide
  change ((84758255666819544834643274542901730:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 90)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 90)) ≤
      ((84758258954077000638944353131774404:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_301).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_090

theorem k5_real_q_node_091 :
    ((83311918648451257011346716800397062:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 91) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 91) ≤
      ((83311922215916123187705326865855017:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 91 = 306 := by decide
  change ((83311918648451257011346716800397062:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 91)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 91)) ≤
      ((83311922215916123187705326865855017:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_306).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_091

theorem k5_real_q_node_092 :
    ((81743696204127880013776151029137589:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 92) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 92) ≤
      ((81743700068755910549840028649181153:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 92 = 311 := by decide
  change ((81743696204127880013776151029137589:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 92)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 92)) ≤
      ((81743700068755910549840028649181153:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_311).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_092

theorem k5_real_q_node_093 :
    ((80046517367316252715517148815970185:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 93) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 93) ≤
      ((80046521545588455608868443667247256:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 93 = 316 := by decide
  change ((80046517367316252715517148815970185:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 93)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 93)) ≤
      ((80046521545588455608868443667247256:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_316).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_093

theorem k5_real_q_node_094 :
    ((78213594464761616335477416009611615:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 94) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 94) ≤
      ((78213598972278823841668359263048625:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 94 = 321 := by decide
  change ((78213594464761616335477416009611615:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 94)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 94)) ≤
      ((78213598972278823841668359263048625:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_321).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_094

theorem k5_real_q_node_095 :
    ((76238611063077796076951778090316026:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 95) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 95) ≤
      ((76238615914074547627500058584061074:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 95 = 326 := by decide
  change ((76238611063077796076951778090316026:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 95)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 95)) ≤
      ((76238615914074547627500058584061074:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_326).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_095
end GPT6HardClose
