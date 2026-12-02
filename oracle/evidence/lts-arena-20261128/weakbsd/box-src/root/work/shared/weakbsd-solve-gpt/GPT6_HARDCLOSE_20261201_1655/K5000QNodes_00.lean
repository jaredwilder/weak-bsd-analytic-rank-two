import K5000Grid128
import RealNodePair_000
import RealNodePair_001
import RealNodePair_002
/-! All actual exp(-C*t) q brackets for eight original E2605
grid nodes, not just numerical approximations. Replays pinned
individual REAL certificate theorem; outputs exact ℝ inequality.
-/
namespace GPT6HardClose
open GPT6WitnessBridge FearlessSeriesBracket
set_option maxHeartbeats 1000000000
set_option maxRecDepth 20000


theorem k5_real_q_node_000 :
    ((99957371048720478553493042014910196:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 0) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 0) ≤
      ((99957371058716215658864876725519763:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 0 = 0 := by decide
  change ((99957371048720478553493042014910196:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 0)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 0)) ≤
      ((99957371058716215658864876725519763:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_000).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_000

theorem k5_real_q_node_001 :
    ((99952935237485598504913124823725632:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 1) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 1) ≤
      ((99952935248521210207442403409904735:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 1 = 5 := by decide
  change ((99952935237485598504913124823725632:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 1)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 1)) ≤
      ((99952935248521210207442403409904735:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_005).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_001

theorem k5_real_q_node_002 :
    ((99950055217007624821353907431402362:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 2) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 2) ≤
      ((99950055228718366804710099588110525:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 2 = 8 := by decide
  change ((99950055217007624821353907431402362:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 2)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 2)) ≤
      ((99950055228718366804710099588110525:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_008).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_002

theorem k5_real_q_node_003 :
    ((99948037972100700285585421957258497:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 3) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 3) ≤
      ((99948037984284310344069495069114192:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 3 = 10 := by decide
  change ((99948037972100700285585421957258497:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 3)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 3)) ≤
      ((99948037984284310344069495069114192:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_010).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_003

theorem k5_real_q_node_004 :
    ((99945939273713067735746081861749582:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 4) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 4) ≤
      ((99945939286388629474923169548903610:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 4 = 12 := by decide
  change ((99945939273713067735746081861749582:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 4)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 4)) ≤
      ((99945939286388629474923169548903610:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_012).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_004

theorem k5_real_q_node_005 :
    ((99943755834685308625343673759333372:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 5) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 5) ≤
      ((99943755847872674958674524474572162:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 5 = 14 := by decide
  change ((99943755834685308625343673759333372:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 5)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 5)) ≤
      ((99943755847872674958674524474572162:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_014).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_005

theorem k5_real_q_node_006 :
    ((99941484235350197519665259337072186:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 6) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 6) ≤
      ((99941484249070021610989730554637998:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 6 = 16 := by decide
  change ((99941484235350197519665259337072186:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 6)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 6)) ≤
      ((99941484249070021610989730554637998:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_016).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_006

theorem k5_real_q_node_007 :
    ((99939120918203559430085946836128659:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 7) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 7) ≤
      ((99939120932477326874854833215101327:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 7 = 18 := by decide
  change ((99939120918203559430085946836128659:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 7)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 7)) ≤
      ((99939120932477326874854833215101327:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_018).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_007
end GPT6HardClose
