import K5000Grid128
import RealNodePair_003
import RealNodePair_004
/-! All actual exp(-C*t) q brackets for eight original E2605
grid nodes, not just numerical approximations. Replays pinned
individual REAL certificate theorem; outputs exact ℝ inequality.
-/
namespace GPT6HardClose
open GPT6WitnessBridge FearlessSeriesBracket
set_option maxHeartbeats 1000000000
set_option maxRecDepth 20000


theorem k5_real_q_node_016 :
    ((99925793686769148592580921789741008:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 16) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 16) ≤
      ((99925793704166471157076067091632756:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 16 = 28 := by decide
  change ((99925793686769148592580921789741008:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 16)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 16)) ≤
      ((99925793704166471157076067091632756:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_028).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_016

theorem k5_real_q_node_017 :
    ((99924310122311580884276510136627336:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 17) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 17) ≤
      ((99924310140056586442085961337879493:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 17 = 29 := by decide
  change ((99924310122311580884276510136627336:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 17)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 17)) ≤
      ((99924310140056586442085961337879493:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_029).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_017

theorem k5_real_q_node_018 :
    ((99922796909256023826805997531257413:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 18) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 18) ≤
      ((99922796927355655398204015582632228:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 18 = 30 := by decide
  change ((99922796909256023826805997531257413:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 18)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 18)) ≤
      ((99922796927355655398204015582632228:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_030).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_018

theorem k5_real_q_node_019 :
    ((99921253455546883023278470301056574:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 19) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 19) ≤
      ((99921253474008222059356793939518207:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 19 = 31 := by decide
  change ((99921253455546883023278470301056574:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 19)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 19)) ≤
      ((99921253474008222059356793939518207:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_031).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_019

theorem k5_real_q_node_020 :
    ((99919679157324451471208708272212753:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 20) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 20) ≤
      ((99919679176154720605152937079454218:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 20 = 32 := by decide
  change ((99919679157324451471208708272212753:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 20)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 20)) ≤
      ((99919679176154720605152937079454218:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_032).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_020

theorem k5_real_q_node_021 :
    ((99918073398690320742695064037603559:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 21) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 21) ≤
      ((99918073417896886595386975994671112:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 21 = 33 := by decide
  change ((99918073398690320742695064037603559:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 21)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 21)) ≤
      ((99918073417896886595386975994671112:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_033).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_021

theorem k5_real_q_node_022 :
    ((99916435551468160640964646633022106:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 22) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 22) ≤
      ((99916435571058536681968762886310009:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 22 = 34 := by decide
  change ((99916435551468160640964646633022106:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 22)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 22)) ≤
      ((99916435571058536681968762886310009:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_034).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_022

theorem k5_real_q_node_023 :
    ((99914764974959777132015078224952654:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 23) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 23) ≤
      ((99914764994941626597027818033645221:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 23 = 35 := by decide
  change ((99914764974959777132015078224952654:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 23)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 23)) ≤
      ((99914764994941626597027818033645221:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_035).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_023
end GPT6HardClose
