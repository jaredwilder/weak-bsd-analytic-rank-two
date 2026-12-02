import K5000Grid128
import RealNodePair_005
import RealNodePair_006
/-! All actual exp(-C*t) q brackets for eight original E2605
grid nodes, not just numerical approximations. Replays pinned
individual REAL certificate theorem; outputs exact ℝ inequality.
-/
namespace GPT6HardClose
open GPT6WitnessBridge FearlessSeriesBracket
set_option maxHeartbeats 1000000000
set_option maxRecDepth 20000


theorem k5_real_q_node_032 :
    ((99898144726244122499471229019810003:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 32) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 32) ≤
      ((99898144750120309975135918182264059:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 32 = 44 := by decide
  change ((99898144726244122499471229019810003:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 32)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 32)) ≤
      ((99898144750120309975135918182264059:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_044).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_032

theorem k5_real_q_node_033 :
    ((99896108679319946858953237895954517:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 33) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 33) ≤
      ((99896108703673161725633737758057204:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 33 = 45 := by decide
  change ((99896108679319946858953237895954517:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 33)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 33)) ≤
      ((99896108703673161725633737758057204:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_045).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_033

theorem k5_real_q_node_034 :
    ((99894031954207633256145832240233595:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 34) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 34) ≤
      ((99894031979047396019409507394734862:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 34 = 46 := by decide
  change ((99894031954207633256145832240233595:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 34)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 34)) ≤
      ((99894031979047396019409507394734862:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_046).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_034

theorem k5_real_q_node_035 :
    ((99891913739069608136054949564769212:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 35) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 35) ≤
      ((99891913764405628902523920361500640:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 35 = 47 := by decide
  change ((99891913739069608136054949564769212:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 35)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 35)) ≤
      ((99891913764405628902523920361500640:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_047).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_035

theorem k5_real_q_node_036 :
    ((99887549510210249347848581605585416:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 36) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 36) ≤
      ((99887549536568693715559563910055525:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 36 = 49 := by decide
  change ((99887549510210249347848581605585416:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 36)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 36)) ≤
      ((99887549536568693715559563910055525:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_049).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_036

theorem k5_real_q_node_037 :
    ((99883009168886144839038495055675649:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 37) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 37) ≤
      ((99883009196308223845058708698817768:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 37 = 51 := by decide
  change ((99883009168886144839038495055675649:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 37)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 37)) ≤
      ((99883009196308223845058708698817768:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_051).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_037

theorem k5_real_q_node_038 :
    ((99878285616826473415260222750411600:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 38) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 38) ≤
      ((99878285645355055208692930914741454:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 38 = 53 := by decide
  change ((99878285616826473415260222750411600:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 38)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 38)) ≤
      ((99878285645355055208692930914741454:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_053).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_038

theorem k5_real_q_node_039 :
    ((99873371470363387483918461044689326:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 39) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 39) ≤
      ((99873371500043063629999279698815049:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 39 = 55 := by decide
  change ((99873371470363387483918461044689326:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 39)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 39)) ≤
      ((99873371500043063629999279698815049:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_055).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_039
end GPT6HardClose
