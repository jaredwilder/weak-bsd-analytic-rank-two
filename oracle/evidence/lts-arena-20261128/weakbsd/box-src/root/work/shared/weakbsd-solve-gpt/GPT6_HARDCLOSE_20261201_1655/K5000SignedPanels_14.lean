import K5000CMTableGate
import K5000Horner_14
import K5000QNodes_14
import K5000QNodes_15
/-! For eight TRUE signed original E2605 5000-coeff panels, this
Lean proof imports both actual (q) exp certificates and kernel checked
sparse-Horner P/N arithmetic. ONLY assumption is one algebraic
K5000 CM coefficient table equality for all real q. -/
namespace GPT6HardClose
open GPT6FastHarness GPT6CM GPT6SignedBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000


theorem k5_actual_signed_panel_112
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 112).p-(k5Cell 112).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (112+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 112))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 112 (by decide)
    30896263513986552432150102676986237 30896272024871607461291018823664045 28753063573402513557771589114725904 28753071978706177644038538486553318
  · rw [hScale]
    exact (k5_real_q_node_112).1
  · rw [hScale]
    exact (k5_real_q_node_112).2
  · rw [hScale]
    exact (k5_real_q_node_113).1
  · rw [hScale]
    exact (k5_real_q_node_113).2
  · exact k5_panel_112_pos_exact
  · exact k5_panel_112_neg_exact

#print axioms k5_actual_signed_panel_112

theorem k5_actual_signed_panel_113
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 113).p-(k5Cell 113).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (113+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 113))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 113 (by decide)
    28753063573402513557771589114725904 28753071978706177644038538486553318 26641045390171313599880435180722458 26641053654756589486013333414519793
  · rw [hScale]
    exact (k5_real_q_node_113).1
  · rw [hScale]
    exact (k5_real_q_node_113).2
  · rw [hScale]
    exact (k5_real_q_node_114).1
  · rw [hScale]
    exact (k5_real_q_node_114).2
  · exact k5_panel_113_pos_exact
  · exact k5_panel_113_neg_exact

#print axioms k5_actual_signed_panel_113

theorem k5_actual_signed_panel_114
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 114).p-(k5Cell 114).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (114+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 114))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 114 (by decide)
    26641045390171313599880435180722458 26641053654756589486013333414519793 24569165408197319777623581659117141 24569173496562040855521328120603560
  · rw [hScale]
    exact (k5_real_q_node_114).1
  · rw [hScale]
    exact (k5_real_q_node_114).2
  · rw [hScale]
    exact (k5_real_q_node_115).1
  · rw [hScale]
    exact (k5_real_q_node_115).2
  · exact k5_panel_114_pos_exact
  · exact k5_panel_114_neg_exact

#print axioms k5_actual_signed_panel_114

theorem k5_actual_signed_panel_115
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 115).p-(k5Cell 115).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (115+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 115))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 115 (by decide)
    24569165408197319777623581659117141 24569173496562040855521328120603560 22546411025241693751781656441806363 22546418902013460834543626960610377
  · rw [hScale]
    exact (k5_real_q_node_115).1
  · rw [hScale]
    exact (k5_real_q_node_115).2
  · rw [hScale]
    exact (k5_real_q_node_116).1
  · rw [hScale]
    exact (k5_real_q_node_116).2
  · exact k5_panel_115_pos_exact
  · exact k5_panel_115_neg_exact

#print axioms k5_actual_signed_panel_115

theorem k5_actual_signed_panel_116
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 116).p-(k5Cell 116).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (116+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 116))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 116 (by decide)
    22546411025241693751781656441806363 22546418902013460834543626960610377 20581668680165427960030997727909686 20581676310646939981331071573008106
  · rw [hScale]
    exact (k5_real_q_node_116).1
  · rw [hScale]
    exact (k5_real_q_node_116).2
  · rw [hScale]
    exact (k5_real_q_node_117).1
  · rw [hScale]
    exact (k5_real_q_node_117).2
  · exact k5_panel_116_pos_exact
  · exact k5_panel_116_neg_exact

#print axioms k5_actual_signed_panel_116

theorem k5_actual_signed_panel_117
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 117).p-(k5Cell 117).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (117+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 117))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 117 (by decide)
    20581668680165427960030997727909686 20581676310646939981331071573008106 18683580270702620373072680402263814 18683587621458232364955673936102914
  · rw [hScale]
    exact (k5_real_q_node_117).1
  · rw [hScale]
    exact (k5_real_q_node_117).2
  · rw [hScale]
    exact (k5_real_q_node_118).1
  · rw [hScale]
    exact (k5_real_q_node_118).2
  · exact k5_panel_117_pos_exact
  · exact k5_panel_117_neg_exact

#print axioms k5_actual_signed_panel_117

theorem k5_actual_signed_panel_118
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 118).p-(k5Cell 118).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (118+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 118))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 118 (by decide)
    18683580270702620373072680402263814 18683587621458232364955673936102914 16860390622917767150163342978736390 16860397662388936775425961001574411
  · rw [hScale]
    exact (k5_real_q_node_118).1
  · rw [hScale]
    exact (k5_real_q_node_118).2
  · rw [hScale]
    exact (k5_real_q_node_119).1
  · rw [hScale]
    exact (k5_real_q_node_119).2
  · exact k5_panel_118_pos_exact
  · exact k5_panel_118_neg_exact

#print axioms k5_actual_signed_panel_118

theorem k5_actual_signed_panel_119
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 119).p-(k5Cell 119).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (119+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 119))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 119 (by decide)
    16860390622917767150163342978736390 16860397662388936775425961001574411 15119789545679666725349991137961786 15119796244813737372163435790156446
  · rw [hScale]
    exact (k5_real_q_node_119).1
  · rw [hScale]
    exact (k5_real_q_node_119).2
  · rw [hScale]
    exact (k5_real_q_node_120).1
  · rw [hScale]
    exact (k5_real_q_node_120).2
  · exact k5_panel_119_pos_exact
  · exact k5_panel_119_neg_exact

#print axioms k5_actual_signed_panel_119
end GPT6HardClose
