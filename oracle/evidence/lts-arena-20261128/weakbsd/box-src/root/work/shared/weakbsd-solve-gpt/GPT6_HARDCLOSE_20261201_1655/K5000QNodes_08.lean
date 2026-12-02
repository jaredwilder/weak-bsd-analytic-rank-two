import K5000Grid128
import RealNodePair_023
import RealNodePair_024
import RealNodePair_025
import RealNodePair_026
import RealNodePair_027
/-! All actual exp(-C*t) q brackets for eight original E2605
grid nodes, not just numerical approximations. Replays pinned
individual REAL certificate theorem; outputs exact ℝ inequality.
-/
namespace GPT6HardClose
open GPT6WitnessBridge FearlessSeriesBracket
set_option maxHeartbeats 1000000000
set_option maxRecDepth 20000


theorem k5_real_q_node_064 :
    ((98350989660170653929533022708505973:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 64) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 64) ≤
      ((98350990043710519047479635068591330:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 64 = 185 := by decide
  change ((98350989660170653929533022708505973:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 64)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 64)) ≤
      ((98350990043710519047479635068591330:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_185).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_064

theorem k5_real_q_node_065 :
    ((98180929480060287725193311141597635:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 65) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 65) ≤
      ((98180929902787080799663881277607541:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 65 = 190 := by decide
  change ((98180929480060287725193311141597635:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 65)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 65)) ≤
      ((98180929902787080799663881277607541:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_190).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_065

theorem k5_real_q_node_066 :
    ((97993510833657399624049736083520486:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 66) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 66) ≤
      ((97993511299491001404084365256113789:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 66 = 195 := by decide
  change ((97993510833657399624049736083520486:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 66)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 66)) ≤
      ((97993511299491001404084365256113789:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_195).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_066

theorem k5_real_q_node_067 :
    ((97787001034550061499189114788928112:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 67) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 67) ≤
      ((97787001547784134273044502721042818:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 67 = 200 := by decide
  change ((97787001034550061499189114788928112:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 67)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 67)) ≤
      ((97787001547784134273044502721042818:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_200).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_067

theorem k5_real_q_node_068 :
    ((97559502988200769314881845972062671:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 68) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 68) ≤
      ((97559503553534360920407122126310300:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 68 = 205 := by decide
  change ((97559502988200769314881845972062671:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 68)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 68)) ≤
      ((97559503553534360920407122126310300:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_205).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_068

theorem k5_real_q_node_069 :
    ((97308941475492302720527246684424135:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 69) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 69) ≤
      ((97308942098063206382668046980487503:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 69 = 210 := by decide
  change ((97308941475492302720527246684424135:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 69)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 69)) ≤
      ((97308942098063206382668046980487503:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_210).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_069

theorem k5_real_q_node_070 :
    ((97033048720336633708262779292116438:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 70) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 70) ≤
      ((97033049405756372627286389815821947:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 70 = 215 := by decide
  change ((97033048720336633708262779292116438:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 70)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 70)) ≤
      ((97033049405756372627286389815821947:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_215).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_070

theorem k5_real_q_node_071 :
    ((96729349311907403503960058961282834:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 71) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 71) ≤
      ((96729350066297634139027988963478553:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 71 = 220 := by decide
  change ((96729349311907403503960058961282834:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 71)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 71)) ≤
      ((96729350066297634139027988963478553:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_220).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_071
end GPT6HardClose
