import K5000CMTableGate
import K5000Horner_05
import K5000QNodes_05
import K5000QNodes_06
/-! For eight TRUE signed original E2605 5000-coeff panels, this
Lean proof imports both actual (q) exp certificates and kernel checked
sparse-Horner P/N arithmetic. ONLY assumption is one algebraic
K5000 CM coefficient table equality for all real q. -/
namespace GPT6HardClose
open GPT6FastHarness GPT6CM GPT6SignedBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000


theorem k5_actual_signed_panel_040
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 40).p-(k5Cell 40).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (40+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 40))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 40 (by decide)
    99868259049015003584769796247451901 99868259079892157994737045388134918 99862940363616443106397449931955643 99862940395739323694870251083555938
  · rw [hScale]
    exact (k5_real_q_node_040).1
  · rw [hScale]
    exact (k5_real_q_node_040).2
  · rw [hScale]
    exact (k5_real_q_node_041).1
  · rw [hScale]
    exact (k5_real_q_node_041).2
  · exact k5_panel_040_pos_exact
  · exact k5_panel_040_neg_exact

#print axioms k5_actual_signed_panel_040

theorem k5_actual_signed_panel_041
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 41).p-(k5Cell 41).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (41+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 41))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 41 (by decide)
    99862940363616443106397449931955643 99862940395739323694870251083555938 99857407103981428301252713767489406 99857407137400221476603969149950145
  · rw [hScale]
    exact (k5_real_q_node_041).1
  · rw [hScale]
    exact (k5_real_q_node_041).2
  · rw [hScale]
    exact (k5_real_q_node_042).1
  · rw [hScale]
    exact (k5_real_q_node_042).2
  · exact k5_panel_041_pos_exact
  · exact k5_panel_041_neg_exact

#print axioms k5_actual_signed_panel_041

theorem k5_actual_signed_panel_042
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 42).p-(k5Cell 42).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (42+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 42))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 42 (by decide)
    99857407103981428301252713767489406 99857407137400221476603969149950145 99851650626076294570094402528451394 99851650660843202667181687398232383
  · rw [hScale]
    exact (k5_real_q_node_042).1
  · rw [hScale]
    exact (k5_real_q_node_042).2
  · rw [hScale]
    exact (k5_real_q_node_043).1
  · rw [hScale]
    exact (k5_real_q_node_043).2
  · exact k5_panel_042_pos_exact
  · exact k5_panel_042_neg_exact

#print axioms k5_actual_signed_panel_042

theorem k5_actual_signed_panel_043
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 43).p-(k5Cell 43).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (43+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 43))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 43 (by decide)
    99851650626076294570094402528451394 99851650660843202667181687398232383 99845661938687614946062287605616081 99845661974856936714680619282879179
  · rw [hScale]
    exact (k5_real_q_node_043).1
  · rw [hScale]
    exact (k5_real_q_node_043).2
  · rw [hScale]
    exact (k5_real_q_node_044).1
  · rw [hScale]
    exact (k5_real_q_node_044).2
  · exact k5_panel_043_pos_exact
  · exact k5_panel_043_neg_exact

#print axioms k5_actual_signed_panel_043

theorem k5_actual_signed_panel_044
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 44).p-(k5Cell 44).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (44+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 44))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 44 (by decide)
    99845661938687614946062287605616081 99845661974856936714680619282879179 99836222954518300776240226444119629 99836222992897845810133340972073607
  · rw [hScale]
    exact (k5_real_q_node_044).1
  · rw [hScale]
    exact (k5_real_q_node_044).2
  · rw [hScale]
    exact (k5_real_q_node_045).1
  · rw [hScale]
    exact (k5_real_q_node_045).2
  · exact k5_panel_044_pos_exact
  · exact k5_panel_044_neg_exact

#print axioms k5_actual_signed_panel_044

theorem k5_actual_signed_panel_045
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 45).p-(k5Cell 45).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (45+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 45))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 45 (by decide)
    99836222954518300776240226444119629 99836222992897845810133340972073607 99826207204922800545546679675864454 99826207245647394797840088431747361
  · rw [hScale]
    exact (k5_real_q_node_045).1
  · rw [hScale]
    exact (k5_real_q_node_045).2
  · rw [hScale]
    exact (k5_real_q_node_046).1
  · rw [hScale]
    exact (k5_real_q_node_046).2
  · exact k5_panel_045_pos_exact
  · exact k5_panel_045_neg_exact

#print axioms k5_actual_signed_panel_045

theorem k5_actual_signed_panel_046
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 46).p-(k5Cell 46).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (46+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 46))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 46 (by decide)
    99826207204922800545546679675864454 99826207245647394797840088431747361 99815579510256551576292808192298850 99815579553469215798931568423269700
  · rw [hScale]
    exact (k5_real_q_node_046).1
  · rw [hScale]
    exact (k5_real_q_node_046).2
  · rw [hScale]
    exact (k5_real_q_node_047).1
  · rw [hScale]
    exact (k5_real_q_node_047).2
  · exact k5_panel_046_pos_exact
  · exact k5_panel_046_neg_exact

#print axioms k5_actual_signed_panel_046

theorem k5_actual_signed_panel_047
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 47).p-(k5Cell 47).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (47+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 47))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 47 (by decide)
    99815579510256551576292808192298850 99815579553469215798931568423269700 99800392513003150079725369166398531 99800392559770810745401163461320933
  · rw [hScale]
    exact (k5_real_q_node_047).1
  · rw [hScale]
    exact (k5_real_q_node_047).2
  · rw [hScale]
    exact (k5_real_q_node_048).1
  · rw [hScale]
    exact (k5_real_q_node_048).2
  · exact k5_panel_047_pos_exact
  · exact k5_panel_047_neg_exact

#print axioms k5_actual_signed_panel_047
end GPT6HardClose
