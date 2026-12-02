import K5000CMTableGate
import K5000Horner_12
import K5000QNodes_12
import K5000QNodes_13
/-! For eight TRUE signed original E2605 5000-coeff panels, this
Lean proof imports both actual (q) exp certificates and kernel checked
sparse-Horner P/N arithmetic. ONLY assumption is one algebraic
K5000 CM coefficient table equality for all real q. -/
namespace GPT6HardClose
open GPT6FastHarness GPT6CM GPT6SignedBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000


theorem k5_actual_signed_panel_096
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 96).p-(k5Cell 96).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (96+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 96))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 96 (by decide)
    74115945351886515287674186518940566 74115950558658037619992020357416462 71840931152636830782323519231177744 71840936724875138021726198481002836
  · rw [hScale]
    exact (k5_real_q_node_096).1
  · rw [hScale]
    exact (k5_real_q_node_096).2
  · rw [hScale]
    exact (k5_real_q_node_097).1
  · rw [hScale]
    exact (k5_real_q_node_097).2
  · exact k5_panel_096_pos_exact
  · exact k5_panel_096_neg_exact

#print axioms k5_actual_signed_panel_096

theorem k5_actual_signed_panel_097
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 97).p-(k5Cell 97).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (97+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 97))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 97 (by decide)
    71840931152636830782323519231177744 71840936724875138021726198481002836 69410157552545384986201657793922577 69410163496583965566450328440918586
  · rw [hScale]
    exact (k5_real_q_node_097).1
  · rw [hScale]
    exact (k5_real_q_node_097).2
  · rw [hScale]
    exact (k5_real_q_node_098).1
  · rw [hScale]
    exact (k5_real_q_node_098).2
  · exact k5_panel_097_pos_exact
  · exact k5_panel_097_neg_exact

#print axioms k5_actual_signed_panel_097

theorem k5_actual_signed_panel_098
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 98).p-(k5Cell 98).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (98+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 98))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 98 (by decide)
    69410157552545384986201657793922577 69410163496583965566450328440918586 66821806404542168873098012326555768 66821812722513661175371852232131305
  · rw [hScale]
    exact (k5_real_q_node_098).1
  · rw [hScale]
    exact (k5_real_q_node_098).2
  · rw [hScale]
    exact (k5_real_q_node_099).1
  · rw [hScale]
    exact (k5_real_q_node_099).2
  · exact k5_panel_098_pos_exact
  · exact k5_panel_098_neg_exact

#print axioms k5_actual_signed_panel_098

theorem k5_actual_signed_panel_099
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 99).p-(k5Cell 99).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (99+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 99))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 99 (by decide)
    66821806404542168873098012326555768 66821812722513661175371852232131305 64076024485922400085754590534705011 64076031174840366824588995663029766
  · rw [hScale]
    exact (k5_real_q_node_099).1
  · rw [hScale]
    exact (k5_real_q_node_099).2
  · rw [hScale]
    exact (k5_real_q_node_100).1
  · rw [hScale]
    exact (k5_real_q_node_100).2
  · exact k5_panel_099_pos_exact
  · exact k5_panel_099_neg_exact

#print axioms k5_actual_signed_panel_099

theorem k5_actual_signed_panel_100
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 100).p-(k5Cell 100).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (100+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 100))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 100 (by decide)
    64076024485922400085754590534705011 64076031174840366824588995663029766 61175323858239754706696405094013491 61175330909024389665266001043914875
  · rw [hScale]
    exact (k5_real_q_node_100).1
  · rw [hScale]
    exact (k5_real_q_node_100).2
  · rw [hScale]
    exact (k5_real_q_node_101).1
  · rw [hScale]
    exact (k5_real_q_node_101).2
  · exact k5_panel_100_pos_exact
  · exact k5_panel_100_neg_exact

#print axioms k5_actual_signed_panel_100

theorem k5_actual_signed_panel_101
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 101).p-(k5Cell 101).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (101+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 101))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 101 (by decide)
    61175323858239754706696405094013491 61175330909024389665266001043914875 58124999834522612871108779345070229 58125007231001098560510137547054601
  · rw [hScale]
    exact (k5_real_q_node_101).1
  · rw [hScale]
    exact (k5_real_q_node_101).2
  · rw [hScale]
    exact (k5_real_q_node_102).1
  · rw [hScale]
    exact (k5_real_q_node_102).2
  · exact k5_panel_101_pos_exact
  · exact k5_panel_101_neg_exact

#print axioms k5_actual_signed_panel_101

theorem k5_actual_signed_panel_102
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 102).p-(k5Cell 102).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (102+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 102))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 102 (by decide)
    58124999834522612871108779345070229 58125007231001098560510137547054601 54933550909271420275741782721374163 54933558627196672459376290847049707
  · rw [hScale]
    exact (k5_real_q_node_102).1
  · rw [hScale]
    exact (k5_real_q_node_102).2
  · rw [hScale]
    exact (k5_real_q_node_103).1
  · rw [hScale]
    exact (k5_real_q_node_103).2
  · exact k5_panel_102_pos_exact
  · exact k5_panel_102_neg_exact

#print axioms k5_actual_signed_panel_102

theorem k5_actual_signed_panel_103
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 103).p-(k5Cell 103).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (103+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 103))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 103 (by decide)
    54933550909271420275741782721374163 54933558627196672459376290847049707 52286783957585636735561943789844091 52286791909203764118632551830282576
  · rw [hScale]
    exact (k5_real_q_node_103).1
  · rw [hScale]
    exact (k5_real_q_node_103).2
  · rw [hScale]
    exact (k5_real_q_node_104).1
  · rw [hScale]
    exact (k5_real_q_node_104).2
  · exact k5_panel_103_pos_exact
  · exact k5_panel_103_neg_exact

#print axioms k5_actual_signed_panel_103
end GPT6HardClose
