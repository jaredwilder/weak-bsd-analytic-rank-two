import K5000Grid128
import RealNodePair_041
import RealNodePair_042
import RealNodePair_043
import RealNodePair_044
import RealNodePair_045
/-! All actual exp(-C*t) q brackets for eight original E2605
grid nodes, not just numerical approximations. Replays pinned
individual REAL certificate theorem; outputs exact ℝ inequality.
-/
namespace GPT6HardClose
open GPT6WitnessBridge FearlessSeriesBracket
set_option maxHeartbeats 1000000000
set_option maxRecDepth 20000


theorem k5_real_q_node_096 :
    ((74115945351886515287674186518940566:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 96) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 96) ≤
      ((74115950558658037619992020357416462:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 96 = 331 := by decide
  change ((74115945351886515287674186518940566:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 96)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 96)) ≤
      ((74115950558658037619992020357416462:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_331).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_096

theorem k5_real_q_node_097 :
    ((71840931152636830782323519231177744:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 97) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 97) ≤
      ((71840936724875138021726198481002836:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 97 = 336 := by decide
  change ((71840931152636830782323519231177744:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 97)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 97)) ≤
      ((71840936724875138021726198481002836:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_336).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_097

theorem k5_real_q_node_098 :
    ((69410157552545384986201657793922577:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 98) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 98) ≤
      ((69410163496583965566450328440918586:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 98 = 341 := by decide
  change ((69410157552545384986201657793922577:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 98)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 98)) ≤
      ((69410163496583965566450328440918586:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_341).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_098

theorem k5_real_q_node_099 :
    ((66821806404542168873098012326555768:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 99) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 99) ≤
      ((66821812722513661175371852232131305:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 99 = 346 := by decide
  change ((66821806404542168873098012326555768:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 99)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 99)) ≤
      ((66821812722513661175371852232131305:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_346).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_099

theorem k5_real_q_node_100 :
    ((64076024485922400085754590534705011:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 100) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 100) ≤
      ((64076031174840366824588995663029766:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 100 = 351 := by decide
  change ((64076024485922400085754590534705011:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 100)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 100)) ≤
      ((64076031174840366824588995663029766:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_351).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_100

theorem k5_real_q_node_101 :
    ((61175323858239754706696405094013491:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 101) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 101) ≤
      ((61175330909024389665266001043914875:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 101 = 356 := by decide
  change ((61175323858239754706696405094013491:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 101)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 101)) ≤
      ((61175330909024389665266001043914875:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_356).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_101

theorem k5_real_q_node_102 :
    ((58124999834522612871108779345070229:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 102) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 102) ≤
      ((58125007231001098560510137547054601:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 102 = 361 := by decide
  change ((58124999834522612871108779345070229:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 102)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 102)) ≤
      ((58125007231001098560510137547054601:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_361).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_102

theorem k5_real_q_node_103 :
    ((54933550909271420275741782721374163:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 103) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 103) ≤
      ((54933558627196672459376290847049707:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 103 = 366 := by decide
  change ((54933550909271420275741782721374163:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 103)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 103)) ≤
      ((54933558627196672459376290847049707:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_366).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_103
end GPT6HardClose
