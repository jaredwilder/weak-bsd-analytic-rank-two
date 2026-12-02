import K5000Grid128
import RealNodePair_028
import RealNodePair_029
import RealNodePair_030
import RealNodePair_031
import RealNodePair_032
/-! All actual exp(-C*t) q brackets for eight original E2605
grid nodes, not just numerical approximations. Replays pinned
individual REAL certificate theorem; outputs exact ℝ inequality.
-/
namespace GPT6HardClose
open GPT6WitnessBridge FearlessSeriesBracket
set_option maxHeartbeats 1000000000
set_option maxRecDepth 20000


theorem k5_real_q_node_072 :
    ((96395144587559086770030836070666970:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 72) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 72) ≤
      ((96395145417589120996347285912246246:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 72 = 225 := by decide
  change ((96395144587559086770030836070666970:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 72)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 72)) ≤
      ((96395145417589120996347285912246246:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_225).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_072

theorem k5_real_q_node_073 :
    ((96027496626666107315141793579869031:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 73) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 73) ≤
      ((96027497539591137514594597030473910:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 73 = 230 := by decide
  change ((96027496626666107315141793579869031:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 73)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 73)) ≤
      ((96027497539591137514594597030473910:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_230).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_073

theorem k5_real_q_node_074 :
    ((95623212060056994876569552192151721:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 74) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 74) ≤
      ((95623213063756463515285067272500296:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 74 = 235 := by decide
  change ((95623212060056994876569552192151721:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 74)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 74)) ≤
      ((95623213063756463515285067272500296:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_235).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_074

theorem k5_real_q_node_075 :
    ((95178825966235430560751943760570788:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 75) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 75) ≤
      ((95178827069250812409024103709949151:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 75 = 240 := by decide
  change ((95178825966235430560751943760570788:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 75)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 75)) ≤
      ((95178827069250812409024103709949151:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_240).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_075

theorem k5_real_q_node_076 :
    ((94690586206165479245729204140539903:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 76) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 76) ≤
      ((94690587417736535174335383163336095:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 76 = 245 := by decide
  change ((94690586206165479245729204140539903:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 76)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 76)) ≤
      ((94690587417736535174335383163336095:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_245).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_076

theorem k5_real_q_node_077 :
    ((94265705877023021296655580268810105:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 77) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 77) ≤
      ((94265707182581999362284234232439726:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 77 = 249 := by decide
  change ((94265705877023021296655580268810105:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 77)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 77)) ≤
      ((94265707182581999362284234232439726:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_249).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_077

theorem k5_real_q_node_078 :
    ((93807950140901542179259911668765990:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 78) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 78) ≤
      ((93807951547218148260200230740402099:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 78 = 253 := by decide
  change ((93807950140901542179259911668765990:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 78)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 78)) ≤
      ((93807951547218148260200230740402099:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_253).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_078

theorem k5_real_q_node_079 :
    ((93314965551133746099538860139150461:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 79) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 79) ≤
      ((93314967065376298800444902055426198:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 79 = 257 := by decide
  change ((93314965551133746099538860139150461:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 79)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 79)) ≤
      ((93314967065376298800444902055426198:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_257).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_079
end GPT6HardClose
