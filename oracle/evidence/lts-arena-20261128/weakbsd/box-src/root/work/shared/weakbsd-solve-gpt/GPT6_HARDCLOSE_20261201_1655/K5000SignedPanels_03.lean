import K5000CMTableGate
import K5000Horner_03
import K5000QNodes_03
import K5000QNodes_04
/-! For eight TRUE signed original E2605 5000-coeff panels, this
Lean proof imports both actual (q) exp certificates and kernel checked
sparse-Horner P/N arithmetic. ONLY assumption is one algebraic
K5000 CM coefficient table equality for all real q. -/
namespace GPT6HardClose
open GPT6FastHarness GPT6CM GPT6SignedBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000


theorem k5_actual_signed_panel_024
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 24).p-(k5Cell 24).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (24+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 24))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 24 (by decide)
    99913061015696356643890067425889513 99913061036077495509750221441763397 99911323007184803089743916189043937 99911323027973203108123911592656584
  · rw [hScale]
    exact (k5_real_q_node_024).1
  · rw [hScale]
    exact (k5_real_q_node_024).2
  · rw [hScale]
    exact (k5_real_q_node_025).1
  · rw [hScale]
    exact (k5_real_q_node_025).2
  · exact k5_panel_024_pos_exact
  · exact k5_panel_024_neg_exact

#print axioms k5_actual_signed_panel_024

theorem k5_actual_signed_panel_025
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 25).p-(k5Cell 25).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (25+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 25))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 25 (by decide)
    99911323007184803089743916189043937 99911323027973203108123911592656584 99909550269649072203831825291961681 99909550290852863994750367172991258
  · rw [hScale]
    exact (k5_real_q_node_025).1
  · rw [hScale]
    exact (k5_real_q_node_025).2
  · rw [hScale]
    exact (k5_real_q_node_026).1
  · rw [hScale]
    exact (k5_real_q_node_026).2
  · exact k5_panel_025_pos_exact
  · exact k5_panel_025_neg_exact

#print axioms k5_actual_signed_panel_025

theorem k5_actual_signed_panel_026
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 26).p-(k5Cell 26).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (26+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 26))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 26 (by decide)
    99909550269649072203831825291961681 99909550290852863994750367172991258 99907742109766405981459846463415207 99907742131393882187778001515470266
  · rw [hScale]
    exact (k5_real_q_node_026).1
  · rw [hScale]
    exact (k5_real_q_node_026).2
  · rw [hScale]
    exact (k5_real_q_node_027).1
  · rw [hScale]
    exact (k5_real_q_node_027).2
  · exact k5_panel_026_pos_exact
  · exact k5_panel_026_neg_exact

#print axioms k5_actual_signed_panel_026

theorem k5_actual_signed_panel_027
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 27).p-(k5Cell 27).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (27+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 27))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 27 (by decide)
    99907742109766405981459846463415207 99907742131393882187778001515470266 99905897820398368184289489477778706 99905897842457986688374135934960425
  · rw [hScale]
    exact (k5_real_q_node_027).1
  · rw [hScale]
    exact (k5_real_q_node_027).2
  · rw [hScale]
    exact (k5_real_q_node_028).1
  · rw [hScale]
    exact (k5_real_q_node_028).2
  · exact k5_panel_027_pos_exact
  · exact k5_panel_027_neg_exact

#print axioms k5_actual_signed_panel_027

theorem k5_actual_signed_panel_028
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 28).p-(k5Cell 28).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (28+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 28))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 28 (by decide)
    99905897820398368184289489477778706 99905897842457986688374135934960425 99904016680316580010764066171455842 99904016702816967214524873325746453
  · rw [hScale]
    exact (k5_real_q_node_028).1
  · rw [hScale]
    exact (k5_real_q_node_028).2
  · rw [hScale]
    exact (k5_real_q_node_029).1
  · rw [hScale]
    exact (k5_real_q_node_029).2
  · exact k5_panel_028_pos_exact
  · exact k5_panel_028_neg_exact

#print axioms k5_actual_signed_panel_028

theorem k5_actual_signed_panel_029
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 29).p-(k5Cell 29).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (29+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 29))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 29 (by decide)
    99904016680316580010764066171455842 99904016702816967214524873325746453 99902097953923053137351596763234462 99902097976873007306880323770863737
  · rw [hScale]
    exact (k5_real_q_node_029).1
  · rw [hScale]
    exact (k5_real_q_node_029).2
  · rw [hScale]
    exact (k5_real_q_node_030).1
  · rw [hScale]
    exact (k5_real_q_node_030).2
  · exact k5_panel_029_pos_exact
  · exact k5_panel_029_neg_exact

#print axioms k5_actual_signed_panel_029

theorem k5_actual_signed_panel_030
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 30).p-(k5Cell 30).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (30+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 30))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 30 (by decide)
    99902097953923053137351596763234462 99902097976873007306880323770863737 99900140890965015409325535389762257 99900140914373510085389457822624020
  · rw [hScale]
    exact (k5_real_q_node_030).1
  · rw [hScale]
    exact (k5_real_q_node_030).2
  · rw [hScale]
    exact (k5_real_q_node_031).1
  · rw [hScale]
    exact (k5_real_q_node_031).2
  · exact k5_panel_030_pos_exact
  · exact k5_panel_030_neg_exact

#print axioms k5_actual_signed_panel_030

theorem k5_actual_signed_panel_031
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 31).p-(k5Cell 31).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (31+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 31))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 31 (by decide)
    99900140890965015409325535389762257 99900140914373510085389457822624020 99898144726244122499471229019810003 99898144750120309975135918182264059
  · rw [hScale]
    exact (k5_real_q_node_031).1
  · rw [hScale]
    exact (k5_real_q_node_031).2
  · rw [hScale]
    exact (k5_real_q_node_032).1
  · rw [hScale]
    exact (k5_real_q_node_032).2
  · exact k5_panel_031_pos_exact
  · exact k5_panel_031_neg_exact

#print axioms k5_actual_signed_panel_031
end GPT6HardClose
