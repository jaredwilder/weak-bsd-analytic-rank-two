import K5000CMTableGate
import K5000Horner_11
import K5000QNodes_11
import K5000QNodes_12
/-! For eight TRUE signed original E2605 5000-coeff panels, this
Lean proof imports both actual (q) exp certificates and kernel checked
sparse-Horner P/N arithmetic. ONLY assumption is one algebraic
K5000 CM coefficient table equality for all real q. -/
namespace GPT6HardClose
open GPT6FastHarness GPT6CM GPT6SignedBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000


theorem k5_actual_signed_panel_088
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 88).p-(k5Cell 88).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (88+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 88))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 88 (by decide)
    86836845251220948223052336365368819 86836848125668380806222464833303383 85832404448808940760196926957260983 85832407524213825195575479583222904
  · rw [hScale]
    exact (k5_real_q_node_088).1
  · rw [hScale]
    exact (k5_real_q_node_088).2
  · rw [hScale]
    exact (k5_real_q_node_089).1
  · rw [hScale]
    exact (k5_real_q_node_089).2
  · exact k5_panel_088_pos_exact
  · exact k5_panel_088_neg_exact

#print axioms k5_actual_signed_panel_088

theorem k5_actual_signed_panel_089
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 89).p-(k5Cell 89).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (89+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 89))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 89 (by decide)
    85832404448808940760196926957260983 85832407524213825195575479583222904 84758255666819544834643274542901730 84758258954077000638944353131774404
  · rw [hScale]
    exact (k5_real_q_node_089).1
  · rw [hScale]
    exact (k5_real_q_node_089).2
  · rw [hScale]
    exact (k5_real_q_node_090).1
  · rw [hScale]
    exact (k5_real_q_node_090).2
  · exact k5_panel_089_pos_exact
  · exact k5_panel_089_neg_exact

#print axioms k5_actual_signed_panel_089

theorem k5_actual_signed_panel_090
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 90).p-(k5Cell 90).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (90+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 90))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 90 (by decide)
    84758255666819544834643274542901730 84758258954077000638944353131774404 83311918648451257011346716800397062 83311922215916123187705326865855017
  · rw [hScale]
    exact (k5_real_q_node_090).1
  · rw [hScale]
    exact (k5_real_q_node_090).2
  · rw [hScale]
    exact (k5_real_q_node_091).1
  · rw [hScale]
    exact (k5_real_q_node_091).2
  · exact k5_panel_090_pos_exact
  · exact k5_panel_090_neg_exact

#print axioms k5_actual_signed_panel_090

theorem k5_actual_signed_panel_091
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 91).p-(k5Cell 91).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (91+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 91))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 91 (by decide)
    83311918648451257011346716800397062 83311922215916123187705326865855017 81743696204127880013776151029137589 81743700068755910549840028649181153
  · rw [hScale]
    exact (k5_real_q_node_091).1
  · rw [hScale]
    exact (k5_real_q_node_091).2
  · rw [hScale]
    exact (k5_real_q_node_092).1
  · rw [hScale]
    exact (k5_real_q_node_092).2
  · exact k5_panel_091_pos_exact
  · exact k5_panel_091_neg_exact

#print axioms k5_actual_signed_panel_091

theorem k5_actual_signed_panel_092
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 92).p-(k5Cell 92).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (92+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 92))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 92 (by decide)
    81743696204127880013776151029137589 81743700068755910549840028649181153 80046517367316252715517148815970185 80046521545588455608868443667247256
  · rw [hScale]
    exact (k5_real_q_node_092).1
  · rw [hScale]
    exact (k5_real_q_node_092).2
  · rw [hScale]
    exact (k5_real_q_node_093).1
  · rw [hScale]
    exact (k5_real_q_node_093).2
  · exact k5_panel_092_pos_exact
  · exact k5_panel_092_neg_exact

#print axioms k5_actual_signed_panel_092

theorem k5_actual_signed_panel_093
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 93).p-(k5Cell 93).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (93+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 93))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 93 (by decide)
    80046517367316252715517148815970185 80046521545588455608868443667247256 78213594464761616335477416009611615 78213598972278823841668359263048625
  · rw [hScale]
    exact (k5_real_q_node_093).1
  · rw [hScale]
    exact (k5_real_q_node_093).2
  · rw [hScale]
    exact (k5_real_q_node_094).1
  · rw [hScale]
    exact (k5_real_q_node_094).2
  · exact k5_panel_093_pos_exact
  · exact k5_panel_093_neg_exact

#print axioms k5_actual_signed_panel_093

theorem k5_actual_signed_panel_094
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 94).p-(k5Cell 94).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (94+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 94))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 94 (by decide)
    78213594464761616335477416009611615 78213598972278823841668359263048625 76238611063077796076951778090316026 76238615914074547627500058584061074
  · rw [hScale]
    exact (k5_real_q_node_094).1
  · rw [hScale]
    exact (k5_real_q_node_094).2
  · rw [hScale]
    exact (k5_real_q_node_095).1
  · rw [hScale]
    exact (k5_real_q_node_095).2
  · exact k5_panel_094_pos_exact
  · exact k5_panel_094_neg_exact

#print axioms k5_actual_signed_panel_094

theorem k5_actual_signed_panel_095
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 95).p-(k5Cell 95).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (95+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 95))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 95 (by decide)
    76238611063077796076951778090316026 76238615914074547627500058584061074 74115945351886515287674186518940566 74115950558658037619992020357416462
  · rw [hScale]
    exact (k5_real_q_node_095).1
  · rw [hScale]
    exact (k5_real_q_node_095).2
  · rw [hScale]
    exact (k5_real_q_node_096).1
  · rw [hScale]
    exact (k5_real_q_node_096).2
  · exact k5_panel_095_pos_exact
  · exact k5_panel_095_neg_exact

#print axioms k5_actual_signed_panel_095
end GPT6HardClose
