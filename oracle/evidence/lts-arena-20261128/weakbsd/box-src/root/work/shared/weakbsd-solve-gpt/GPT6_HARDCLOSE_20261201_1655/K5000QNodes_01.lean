import K5000Grid128
import RealNodePair_002
import RealNodePair_003
/-! All actual exp(-C*t) q brackets for eight original E2605
grid nodes, not just numerical approximations. Replays pinned
individual REAL certificate theorem; outputs exact ℝ inequality.
-/
namespace GPT6HardClose
open GPT6WitnessBridge FearlessSeriesBracket
set_option maxHeartbeats 1000000000
set_option maxRecDepth 20000


theorem k5_real_q_node_008 :
    ((99936662182361820423443460607836378:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 8) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 8) ≤
      ((99936662197211882717811684115663658:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 8 = 20 := by decide
  change ((99936662182361820423443460607836378:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 8)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 8)) ≤
      ((99936662197211882717811684115663658:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_020).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_008

theorem k5_real_q_node_009 :
    ((99935395835285019110632414650157988:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 9) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 9) ≤
      ((99935395850431890714946095695612427:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 9 = 21 := by decide
  change ((99935395835285019110632414650157988:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 9)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 9)) ≤
      ((99935395850431890714946095695612427:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_021).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_009

theorem k5_real_q_node_010 :
    ((99934104177797797758796667979316930:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 10) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 10) ≤
      ((99934104193247407107598338999031506:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 10 = 22 := by decide
  change ((99934104177797797758796667979316930:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 10)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 10)) ≤
      ((99934104193247407107598338999031506:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_022).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_010

theorem k5_real_q_node_011 :
    ((99932786704359582728555792052847456:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 11) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 11) ≤
      ((99932786720117976512068311291177205:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 11 = 23 := by decide
  change ((99932786704359582728555792052847456:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 11)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 11)) ≤
      ((99932786720117976512068311291177205:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_023).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_011

theorem k5_real_q_node_012 :
    ((99931442899345947747145798069095332:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 12) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 12) ≤
      ((99931442915419293263749900490427960:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 12 = 24 := by decide
  change ((99931442899345947747145798069095332:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 12)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 12)) ≤
      ((99931442915419293263749900490427960:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_024).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_012

theorem k5_real_q_node_013 :
    ((99930072236848025160385099913313758:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 13) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 13) ≤
      ((99930072253242612715636587984160629:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 13 = 25 := by decide
  change ((99930072236848025160385099913313758:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 13)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 13)) ≤
      ((99930072253242612715636587984160629:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_025).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_013

theorem k5_real_q_node_014 :
    ((99928674180467949326253588081097857:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 14) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 14) ≤
      ((99928674197190194679350390626495912:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 14 = 26 := by decide
  change ((99928674180467949326253588081097857:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 14)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 14)) ≤
      ((99928674197190194679350390626495912:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_026).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_014

theorem k5_real_q_node_015 :
    ((99927248183110254564030850339542082:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 15) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 15) ≤
      ((99927248200166701422657553623538561:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 15 = 27 := by decide
  change ((99927248183110254564030850339542082:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 15)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 15)) ≤
      ((99927248200166701422657553623538561:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_027).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_015
end GPT6HardClose
