import K5000CMTableGate
import K5000Horner_00
import K5000QNodes_00
import K5000QNodes_01
/-! For eight TRUE signed original E2605 5000-coeff panels, this
Lean proof imports both actual (q) exp certificates and kernel checked
sparse-Horner P/N arithmetic. ONLY assumption is one algebraic
K5000 CM coefficient table equality for all real q. -/
namespace GPT6HardClose
open GPT6FastHarness GPT6CM GPT6SignedBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000


theorem k5_actual_signed_panel_000
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 0).p-(k5Cell 0).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (0+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 0))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 0 (by decide)
    99957371048720478553493042014910196 99957371058716215658864876725519763 99952935237485598504913124823725632 99952935248521210207442403409904735
  · rw [hScale]
    exact (k5_real_q_node_000).1
  · rw [hScale]
    exact (k5_real_q_node_000).2
  · rw [hScale]
    exact (k5_real_q_node_001).1
  · rw [hScale]
    exact (k5_real_q_node_001).2
  · exact k5_panel_000_pos_exact
  · exact k5_panel_000_neg_exact

#print axioms k5_actual_signed_panel_000

theorem k5_actual_signed_panel_001
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 1).p-(k5Cell 1).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (1+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 1))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 1 (by decide)
    99952935237485598504913124823725632 99952935248521210207442403409904735 99950055217007624821353907431402362 99950055228718366804710099588110525
  · rw [hScale]
    exact (k5_real_q_node_001).1
  · rw [hScale]
    exact (k5_real_q_node_001).2
  · rw [hScale]
    exact (k5_real_q_node_002).1
  · rw [hScale]
    exact (k5_real_q_node_002).2
  · exact k5_panel_001_pos_exact
  · exact k5_panel_001_neg_exact

#print axioms k5_actual_signed_panel_001

theorem k5_actual_signed_panel_002
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 2).p-(k5Cell 2).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (2+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 2))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 2 (by decide)
    99950055217007624821353907431402362 99950055228718366804710099588110525 99948037972100700285585421957258497 99948037984284310344069495069114192
  · rw [hScale]
    exact (k5_real_q_node_002).1
  · rw [hScale]
    exact (k5_real_q_node_002).2
  · rw [hScale]
    exact (k5_real_q_node_003).1
  · rw [hScale]
    exact (k5_real_q_node_003).2
  · exact k5_panel_002_pos_exact
  · exact k5_panel_002_neg_exact

#print axioms k5_actual_signed_panel_002

theorem k5_actual_signed_panel_003
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 3).p-(k5Cell 3).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (3+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 3))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 3 (by decide)
    99948037972100700285585421957258497 99948037984284310344069495069114192 99945939273713067735746081861749582 99945939286388629474923169548903610
  · rw [hScale]
    exact (k5_real_q_node_003).1
  · rw [hScale]
    exact (k5_real_q_node_003).2
  · rw [hScale]
    exact (k5_real_q_node_004).1
  · rw [hScale]
    exact (k5_real_q_node_004).2
  · exact k5_panel_003_pos_exact
  · exact k5_panel_003_neg_exact

#print axioms k5_actual_signed_panel_003

theorem k5_actual_signed_panel_004
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 4).p-(k5Cell 4).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (4+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 4))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 4 (by decide)
    99945939273713067735746081861749582 99945939286388629474923169548903610 99943755834685308625343673759333372 99943755847872674958674524474572162
  · rw [hScale]
    exact (k5_real_q_node_004).1
  · rw [hScale]
    exact (k5_real_q_node_004).2
  · rw [hScale]
    exact (k5_real_q_node_005).1
  · rw [hScale]
    exact (k5_real_q_node_005).2
  · exact k5_panel_004_pos_exact
  · exact k5_panel_004_neg_exact

#print axioms k5_actual_signed_panel_004

theorem k5_actual_signed_panel_005
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 5).p-(k5Cell 5).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (5+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 5))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 5 (by decide)
    99943755834685308625343673759333372 99943755847872674958674524474572162 99941484235350197519665259337072186 99941484249070021610989730554637998
  · rw [hScale]
    exact (k5_real_q_node_005).1
  · rw [hScale]
    exact (k5_real_q_node_005).2
  · rw [hScale]
    exact (k5_real_q_node_006).1
  · rw [hScale]
    exact (k5_real_q_node_006).2
  · exact k5_panel_005_pos_exact
  · exact k5_panel_005_neg_exact

#print axioms k5_actual_signed_panel_005

theorem k5_actual_signed_panel_006
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 6).p-(k5Cell 6).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (6+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 6))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 6 (by decide)
    99941484235350197519665259337072186 99941484249070021610989730554637998 99939120918203559430085946836128659 99939120932477326874854833215101327
  · rw [hScale]
    exact (k5_real_q_node_006).1
  · rw [hScale]
    exact (k5_real_q_node_006).2
  · rw [hScale]
    exact (k5_real_q_node_007).1
  · rw [hScale]
    exact (k5_real_q_node_007).2
  · exact k5_panel_006_pos_exact
  · exact k5_panel_006_neg_exact

#print axioms k5_actual_signed_panel_006

theorem k5_actual_signed_panel_007
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 7).p-(k5Cell 7).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (7+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 7))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 7 (by decide)
    99939120918203559430085946836128659 99939120932477326874854833215101327 99936662182361820423443460607836378 99936662197211882717811684115663658
  · rw [hScale]
    exact (k5_real_q_node_007).1
  · rw [hScale]
    exact (k5_real_q_node_007).2
  · rw [hScale]
    exact (k5_real_q_node_008).1
  · rw [hScale]
    exact (k5_real_q_node_008).2
  · exact k5_panel_007_pos_exact
  · exact k5_panel_007_neg_exact

#print axioms k5_actual_signed_panel_007
end GPT6HardClose
