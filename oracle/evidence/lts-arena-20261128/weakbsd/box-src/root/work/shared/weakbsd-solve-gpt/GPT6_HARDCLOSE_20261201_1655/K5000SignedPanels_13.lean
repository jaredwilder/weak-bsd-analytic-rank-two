import K5000CMTableGate
import K5000Horner_13
import K5000QNodes_13
import K5000QNodes_14
/-! For eight TRUE signed original E2605 5000-coeff panels, this
Lean proof imports both actual (q) exp certificates and kernel checked
sparse-Horner P/N arithmetic. ONLY assumption is one algebraic
K5000 CM coefficient table equality for all real q. -/
namespace GPT6HardClose
open GPT6FastHarness GPT6CM GPT6SignedBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000


theorem k5_actual_signed_panel_104
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 104).p-(k5Cell 104).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (104+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 104))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 104 (by decide)
    52286783957585636735561943789844091 52286791909203764118632551830282576 49565371851062049827937708316160885 49565380010169328351501607138434962
  · rw [hScale]
    exact (k5_real_q_node_104).1
  · rw [hScale]
    exact (k5_real_q_node_104).2
  · rw [hScale]
    exact (k5_real_q_node_105).1
  · rw [hScale]
    exact (k5_real_q_node_105).2
  · exact k5_panel_104_pos_exact
  · exact k5_panel_104_neg_exact

#print axioms k5_actual_signed_panel_104

theorem k5_actual_signed_panel_105
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 105).p-(k5Cell 105).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (105+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 105))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 105 (by decide)
    49565371851062049827937708316160885 49565380010169328351501607138434962 46779035503561789113781466737346850 46779043838765683231644866986321954
  · rw [hScale]
    exact (k5_real_q_node_105).1
  · rw [hScale]
    exact (k5_real_q_node_105).2
  · rw [hScale]
    exact (k5_real_q_node_106).1
  · rw [hScale]
    exact (k5_real_q_node_106).2
  · exact k5_panel_105_pos_exact
  · exact k5_panel_105_neg_exact

#print axioms k5_actual_signed_panel_105

theorem k5_actual_signed_panel_106
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 106).p-(k5Cell 106).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (106+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 106))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 106 (by decide)
    46779035503561789113781466737346850 46779043838765683231644866986321954 43939273927197548616796428073095870 43939282401784325873800187708189727
  · rw [hScale]
    exact (k5_real_q_node_106).1
  · rw [hScale]
    exact (k5_real_q_node_106).2
  · rw [hScale]
    exact (k5_real_q_node_107).1
  · rw [hScale]
    exact (k5_real_q_node_107).2
  · exact k5_panel_106_pos_exact
  · exact k5_panel_106_neg_exact

#print axioms k5_actual_signed_panel_106

theorem k5_actual_signed_panel_107
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 107).p-(k5Cell 107).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (107+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 107))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 107 (by decide)
    43939273927197548616796428073095870 43939282401784325873800187708189727 41059387573258800272173072066584867 41059396145192686335400749483365680
  · rw [hScale]
    exact (k5_real_q_node_107).1
  · rw [hScale]
    exact (k5_real_q_node_107).2
  · rw [hScale]
    exact (k5_real_q_node_108).1
  · rw [hScale]
    exact (k5_real_q_node_108).2
  · exact k5_panel_107_pos_exact
  · exact k5_panel_107_neg_exact

#print axioms k5_actual_signed_panel_107

theorem k5_actual_signed_panel_108
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 108).p-(k5Cell 108).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (108+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 108))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 108 (by decide)
    41059387573258800272173072066584867 41059396145192686335400749483365680 38154452145151894993802500316344850 38154460767236064852332037505185629
  · rw [hScale]
    exact (k5_real_q_node_108).1
  · rw [hScale]
    exact (k5_real_q_node_108).2
  · rw [hScale]
    exact (k5_real_q_node_109).1
  · rw [hScale]
    exact (k5_real_q_node_109).2
  · exact k5_panel_108_pos_exact
  · exact k5_panel_108_neg_exact

#print axioms k5_actual_signed_panel_108

theorem k5_actual_signed_panel_109
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 109).p-(k5Cell 109).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (109+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 109))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 109 (by decide)
    38154452145151894993802500316344850 38154460767236064852332037505185629 35241232666408418119569097896591776 35241241286637713043257195789450117
  · rw [hScale]
    exact (k5_real_q_node_109).1
  · rw [hScale]
    exact (k5_real_q_node_109).2
  · rw [hScale]
    exact (k5_real_q_node_110).1
  · rw [hScale]
    exact (k5_real_q_node_110).2
  · exact k5_panel_109_pos_exact
  · exact k5_panel_109_neg_exact

#print axioms k5_actual_signed_panel_109

theorem k5_actual_signed_panel_110
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 110).p-(k5Cell 110).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (110+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 110))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 110 (by decide)
    35241232666408418119569097896591776 35241241286637713043257195789450117 33061838026768621350772685307058825 33061846608901603649244866436768701
  · rw [hScale]
    exact (k5_real_q_node_110).1
  · rw [hScale]
    exact (k5_real_q_node_110).2
  · rw [hScale]
    exact (k5_real_q_node_111).1
  · rw [hScale]
    exact (k5_real_q_node_111).2
  · exact k5_panel_110_pos_exact
  · exact k5_panel_110_neg_exact

#print axioms k5_actual_signed_panel_110

theorem k5_actual_signed_panel_111
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 111).p-(k5Cell 111).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (111+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 111))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 111 (by decide)
    33061838026768621350772685307058825 33061846608901603649244866436768701 30896263513986552432150102676986237 30896272024871607461291018823664045
  · rw [hScale]
    exact (k5_real_q_node_111).1
  · rw [hScale]
    exact (k5_real_q_node_111).2
  · rw [hScale]
    exact (k5_real_q_node_112).1
  · rw [hScale]
    exact (k5_real_q_node_112).2
  · exact k5_panel_111_pos_exact
  · exact k5_panel_111_neg_exact

#print axioms k5_actual_signed_panel_111
end GPT6HardClose
