import K5000Grid128
import RealNodePair_017
import RealNodePair_018
import RealNodePair_019
import RealNodePair_020
import RealNodePair_021
import RealNodePair_022
/-! All actual exp(-C*t) q brackets for eight original E2605
grid nodes, not just numerical approximations. Replays pinned
individual REAL certificate theorem; outputs exact ℝ inequality.
-/
namespace GPT6HardClose
open GPT6WitnessBridge FearlessSeriesBracket
set_option maxHeartbeats 1000000000
set_option maxRecDepth 20000


theorem k5_real_q_node_056 :
    ((99359342571517387517703685657124153:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 56) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 56) ≤
      ((99359342721289943344188506596415809:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 56 = 137 := by decide
  change ((99359342571517387517703685657124153:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 56)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 56)) ≤
      ((99359342721289943344188506596415809:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_137).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_056

theorem k5_real_q_node_057 :
    ((99264437136388920294054016774865478:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 57) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 57) ≤
      ((99264437308266178990596418435982376:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 57 = 144 := by decide
  change ((99264437136388920294054016774865478:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 57)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 57)) ≤
      ((99264437308266178990596418435982376:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_144).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_057

theorem k5_real_q_node_058 :
    ((99172021934523434869224104981910863:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 58) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 58) ≤
      ((99172022127904938387754176930562549:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 58 = 150 := by decide
  change ((99172021934523434869224104981910863:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 58)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 58)) ≤
      ((99172022127904938387754176930562549:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_150).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_058

theorem k5_real_q_node_059 :
    ((99068050408729084287770302814489083:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 59) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 59) ≤
      ((99068050626279747600007445367020884:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 59 = 156 := by decide
  change ((99068050408729084287770302814489083:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 59)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 59)) ≤
      ((99068050626279747600007445367020884:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_156).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_059

theorem k5_real_q_node_060 :
    ((98951092076937678594517823564056499:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 60) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 60) ≤
      ((98951092321645819511542895469580813:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 60 = 162 := by decide
  change ((98951092076937678594517823564056499:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 60)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 60)) ≤
      ((98951092321645819511542895469580813:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_162).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_060

theorem k5_real_q_node_061 :
    ((98819543299726047170356640148111705:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 61) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 61) ≤
      ((98819543574940792772448838249738101:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 61 = 168 := by decide
  change ((98819543299726047170356640148111705:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 61)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 61)) ≤
      ((98819543574940792772448838249738101:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_168).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_061

theorem k5_real_q_node_062 :
    ((98671607371742053165007472151244948:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 62) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 62) ≤
      ((98671607681214572363746121194209612:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 62 = 174 := by decide
  change ((98671607371742053165007472151244948:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 62)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 62)) ≤
      ((98671607681214572363746121194209612:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_174).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_062

theorem k5_real_q_node_063 :
    ((98505272610474529072284348580548904:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 63) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 63) ≤
      ((98505272958403341851622438367083716:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 63 = 180 := by decide
  change ((98505272610474529072284348580548904:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 63)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 63)) ≤
      ((98505272958403341851622438367083716:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_180).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_063
end GPT6HardClose
