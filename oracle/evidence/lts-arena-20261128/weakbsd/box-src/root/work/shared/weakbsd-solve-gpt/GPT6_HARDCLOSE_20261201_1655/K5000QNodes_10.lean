import K5000Grid128
import RealNodePair_032
import RealNodePair_033
import RealNodePair_034
import RealNodePair_035
import RealNodePair_036
/-! All actual exp(-C*t) q brackets for eight original E2605
grid nodes, not just numerical approximations. Replays pinned
individual REAL certificate theorem; outputs exact ℝ inequality.
-/
namespace GPT6HardClose
open GPT6WitnessBridge FearlessSeriesBracket
set_option maxHeartbeats 1000000000
set_option maxRecDepth 20000


theorem k5_real_q_node_080 :
    ((92784262658788670938499688393027793:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 80) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 80) ≤
      ((92784264288531784085357706644615671:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 80 = 261 := by decide
  change ((92784262658788670938499688393027793:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 80)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 80)) ≤
      ((92784264288531784085357706644615671:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_261).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_080

theorem k5_real_q_node_081 :
    ((92213213926131224606392128633518898:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 81) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 81) ≤
      ((92213215679360362716326400804997806:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 81 = 265 := by decide
  change ((92213213926131224606392128633518898:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 81)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 81)) ≤
      ((92213215679360362716326400804997806:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_265).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_081

theorem k5_real_q_node_082 :
    ((91599052821824796558482600186048018:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 82) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 82) ≤
      ((91599054706936941069666557793473504:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 82 = 269 := by decide
  change ((91599052821824796558482600186048018:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 82)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 82)) ≤
      ((91599054706936941069666557793473504:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_269).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_082

theorem k5_real_q_node_083 :
    ((90938874374427409510739757997391194:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 83) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 83) ≤
      ((90938876400226958559481693126343019:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 83 = 273 := by decide
  change ((90938874374427409510739757997391194:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 83)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 83)) ≤
      ((90938876400226958559481693126343019:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_273).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_083

theorem k5_real_q_node_084 :
    ((90229637501340148331799938160726079:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 84) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 84) ≤
      ((90229639677029047465205077568665253:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 84 = 277 := by decide
  change ((90229637501340148331799938160726079:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 84)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 84)) ≤
      ((90229639677029047465205077568665253:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_277).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_084

theorem k5_real_q_node_085 :
    ((89468169474381151412141425480640538:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 85) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 85) ≤
      ((89468171809542117550496239308927868:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 85 = 281 := by decide
  change ((89468169474381151412141425480640538:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 85)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 85)) ≤
      ((89468171809542117550496239308927868:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_281).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_085

theorem k5_real_q_node_086 :
    ((88651172930228332226789900041312785:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 86) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 86) ≤
      ((88651175434799889823498129959486890:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 86 = 285 := by decide
  change ((88651172930228332226789900041312785:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 86)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 86)) ≤
      ((88651175434799889823498129959486890:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_285).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_086

theorem k5_real_q_node_087 :
    ((87775235883493144654522490380821010:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 87) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 87) ≤
      ((87775238567735043584958696397821679:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 87 = 289 := by decide
  change ((87775235883493144654522490380821010:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 87)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 87)) ≤
      ((87775238567735043584958696397821679:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_289).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_087
end GPT6HardClose
