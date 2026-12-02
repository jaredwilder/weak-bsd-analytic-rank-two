import K5000Grid128
import RealNodePair_053
import RealNodePair_054
import RealNodePair_055
/-! All actual exp(-C*t) q brackets for eight original E2605
grid nodes, not just numerical approximations. Replays pinned
individual REAL certificate theorem; outputs exact ℝ inequality.
-/
namespace GPT6HardClose
open GPT6WitnessBridge FearlessSeriesBracket
set_option maxHeartbeats 1000000000
set_option maxRecDepth 20000


theorem k5_real_q_node_120 :
    ((15119789545679666725349991137961786:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 120) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 120) ≤
      ((15119796244813737372163435790156446:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 120 = 424 := by decide
  change ((15119789545679666725349991137961786:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 120)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 120)) ≤
      ((15119796244813737372163435790156446:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_424).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_120

theorem k5_real_q_node_121 :
    ((13468752803530866347730007462177613:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 121) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 121) ≤
      ((13468759136404565472521837614504565:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 121 = 427 := by decide
  change ((13468752803530866347730007462177613:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 121)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 121)) ≤
      ((13468759136404565472521837614504565:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_427).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_121

theorem k5_real_q_node_122 :
    ((11913387077225186884422875371266348:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 122) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 122) ≤
      ((11913393021641517691354159362095538:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 122 = 430 := by decide
  change ((11913387077225186884422875371266348:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 122)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 122)) ≤
      ((11913393021641517691354159362095538:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_430).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_122

theorem k5_real_q_node_123 :
    ((10458784591727605928938289909394701:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 123) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 123) ≤
      ((10458790129762735468240469423635317:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 123 = 433 := by decide
  change ((10458784591727605928938289909394701:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 123)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 123)) ≤
      ((10458790129762735468240469423635317:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_433).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_123

theorem k5_real_q_node_124 :
    ((9108893508839570114927970487546347:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 124) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 124) ≤
      ((9108898627315143012659175993317286:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 124 = 436 := by decide
  change ((9108893508839570114927970487546347:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 124)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 124)) ≤
      ((9108898627315143012659175993317286:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_436).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_124

theorem k5_real_q_node_125 :
    ((7866410335695656586288606175492923:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 125) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 125) ≤
      ((7866415026551965223326781027617629:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 125 = 439 := by decide
  change ((7866410335695656586288606175492923:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 125)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 125)) ≤
      ((7866415026551965223326781027617629:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_439).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_125

theorem k5_real_q_node_126 :
    ((6732700424549909524566702908418467:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 126) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 126) ≤
      ((6732704685096775382103217059690342:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 126 = 442 := by decide
  change ((6732700424549909524566702908418467:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 126)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 126)) ≤
      ((6732704685096775382103217059690342:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_442).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_126

theorem k5_real_q_node_127 :
    ((5707752077805539518779278578649490:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 127) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 127) ≤
      ((5707755910830794122030871613980083:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 127 = 445 := by decide
  change ((5707752077805539518779278578649490:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 127)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 127)) ≤
      ((5707755910830794122030871613980083:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_445).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_127
end GPT6HardClose
