import K5000Grid128
import RealNodePair_046
import RealNodePair_047
import RealNodePair_048
import RealNodePair_049
/-! All actual exp(-C*t) q brackets for eight original E2605
grid nodes, not just numerical approximations. Replays pinned
individual REAL certificate theorem; outputs exact ℝ inequality.
-/
namespace GPT6HardClose
open GPT6WitnessBridge FearlessSeriesBracket
set_option maxHeartbeats 1000000000
set_option maxRecDepth 20000


theorem k5_real_q_node_104 :
    ((52286783957585636735561943789844091:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 104) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 104) ≤
      ((52286791909203764118632551830282576:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 104 = 370 := by decide
  change ((52286783957585636735561943789844091:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 104)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 104)) ≤
      ((52286791909203764118632551830282576:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_370).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_104

theorem k5_real_q_node_105 :
    ((49565371851062049827937708316160885:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 105) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 105) ≤
      ((49565380010169328351501607138434962:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 105 = 374 := by decide
  change ((49565371851062049827937708316160885:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 105)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 105)) ≤
      ((49565380010169328351501607138434962:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_374).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_105

theorem k5_real_q_node_106 :
    ((46779035503561789113781466737346850:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 106) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 106) ≤
      ((46779043838765683231644866986321954:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 106 = 378 := by decide
  change ((46779035503561789113781466737346850:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 106)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 106)) ≤
      ((46779043838765683231644866986321954:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_378).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_106

theorem k5_real_q_node_107 :
    ((43939273927197548616796428073095870:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 107) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 107) ≤
      ((43939282401784325873800187708189727:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 107 = 382 := by decide
  change ((43939273927197548616796428073095870:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 107)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 107)) ≤
      ((43939282401784325873800187708189727:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_382).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_107

theorem k5_real_q_node_108 :
    ((41059387573258800272173072066584867:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 108) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 108) ≤
      ((41059396145192686335400749483365680:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 108 = 386 := by decide
  change ((41059387573258800272173072066584867:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 108)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 108)) ≤
      ((41059396145192686335400749483365680:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_386).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_108

theorem k5_real_q_node_109 :
    ((38154452145151894993802500316344850:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 109) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 109) ≤
      ((38154460767236064852332037505185629:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 109 = 390 := by decide
  change ((38154452145151894993802500316344850:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 109)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 109)) ≤
      ((38154460767236064852332037505185629:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_390).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_109

theorem k5_real_q_node_110 :
    ((35241232666408418119569097896591776:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 110) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 110) ≤
      ((35241241286637713043257195789450117:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 110 = 394 := by decide
  change ((35241232666408418119569097896591776:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 110)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 110)) ≤
      ((35241241286637713043257195789450117:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_394).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_110

theorem k5_real_q_node_111 :
    ((33061838026768621350772685307058825:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 111) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node 111) ≤
      ((33061846608901603649244866436768701:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hIdx : k5Index 111 = 397 := by decide
  change ((33061838026768621350772685307058825:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 111)) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (k5Index 111)) ≤
      ((33061846608901603649244866436768701:ℕ):ℝ)/(FearlessGridWitness.S:ℝ)
  rw [hIdx]
  have h := (GPT6WitnessBridge.real_node_pair_397).2.2
  constructor
  · convert h.1 using 1 <;> norm_num [FearlessGridWitness.S]
  · convert h.2 using 1 <;> norm_num [FearlessGridWitness.S]
#print axioms k5_real_q_node_111
end GPT6HardClose
