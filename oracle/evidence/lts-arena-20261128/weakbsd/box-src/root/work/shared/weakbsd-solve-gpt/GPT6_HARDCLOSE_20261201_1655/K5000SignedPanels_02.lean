import K5000CMTableGate
import K5000Horner_02
import K5000QNodes_02
import K5000QNodes_03
/-! For eight TRUE signed original E2605 5000-coeff panels, this
Lean proof imports both actual (q) exp certificates and kernel checked
sparse-Horner P/N arithmetic. ONLY assumption is one algebraic
K5000 CM coefficient table equality for all real q. -/
namespace GPT6HardClose
open GPT6FastHarness GPT6CM GPT6SignedBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000


theorem k5_actual_signed_panel_016
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 16).p-(k5Cell 16).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (16+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 16))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 16 (by decide)
    99925793686769148592580921789741008 99925793704166471157076067091632756 99924310122311580884276510136627336 99924310140056586442085961337879493
  · rw [hScale]
    exact (k5_real_q_node_016).1
  · rw [hScale]
    exact (k5_real_q_node_016).2
  · rw [hScale]
    exact (k5_real_q_node_017).1
  · rw [hScale]
    exact (k5_real_q_node_017).2
  · exact k5_panel_016_pos_exact
  · exact k5_panel_016_neg_exact

#print axioms k5_actual_signed_panel_016

theorem k5_actual_signed_panel_017
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 17).p-(k5Cell 17).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (17+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 17))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 17 (by decide)
    99924310122311580884276510136627336 99924310140056586442085961337879493 99922796909256023826805997531257413 99922796927355655398204015582632228
  · rw [hScale]
    exact (k5_real_q_node_017).1
  · rw [hScale]
    exact (k5_real_q_node_017).2
  · rw [hScale]
    exact (k5_real_q_node_018).1
  · rw [hScale]
    exact (k5_real_q_node_018).2
  · exact k5_panel_017_pos_exact
  · exact k5_panel_017_neg_exact

#print axioms k5_actual_signed_panel_017

theorem k5_actual_signed_panel_018
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 18).p-(k5Cell 18).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (18+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 18))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 18 (by decide)
    99922796909256023826805997531257413 99922796927355655398204015582632228 99921253455546883023278470301056574 99921253474008222059356793939518207
  · rw [hScale]
    exact (k5_real_q_node_018).1
  · rw [hScale]
    exact (k5_real_q_node_018).2
  · rw [hScale]
    exact (k5_real_q_node_019).1
  · rw [hScale]
    exact (k5_real_q_node_019).2
  · exact k5_panel_018_pos_exact
  · exact k5_panel_018_neg_exact

#print axioms k5_actual_signed_panel_018

theorem k5_actual_signed_panel_019
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 19).p-(k5Cell 19).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (19+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 19))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 19 (by decide)
    99921253455546883023278470301056574 99921253474008222059356793939518207 99919679157324451471208708272212753 99919679176154720605152937079454218
  · rw [hScale]
    exact (k5_real_q_node_019).1
  · rw [hScale]
    exact (k5_real_q_node_019).2
  · rw [hScale]
    exact (k5_real_q_node_020).1
  · rw [hScale]
    exact (k5_real_q_node_020).2
  · exact k5_panel_019_pos_exact
  · exact k5_panel_019_neg_exact

#print axioms k5_actual_signed_panel_019

theorem k5_actual_signed_panel_020
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 20).p-(k5Cell 20).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (20+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 20))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 20 (by decide)
    99919679157324451471208708272212753 99919679176154720605152937079454218 99918073398690320742695064037603559 99918073417896886595386975994671112
  · rw [hScale]
    exact (k5_real_q_node_020).1
  · rw [hScale]
    exact (k5_real_q_node_020).2
  · rw [hScale]
    exact (k5_real_q_node_021).1
  · rw [hScale]
    exact (k5_real_q_node_021).2
  · exact k5_panel_020_pos_exact
  · exact k5_panel_020_neg_exact

#print axioms k5_actual_signed_panel_020

theorem k5_actual_signed_panel_021
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 21).p-(k5Cell 21).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (21+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 21))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 21 (by decide)
    99918073398690320742695064037603559 99918073417896886595386975994671112 99916435551468160640964646633022106 99916435571058536681968762886310009
  · rw [hScale]
    exact (k5_real_q_node_021).1
  · rw [hScale]
    exact (k5_real_q_node_021).2
  · rw [hScale]
    exact (k5_real_q_node_022).1
  · rw [hScale]
    exact (k5_real_q_node_022).2
  · exact k5_panel_021_pos_exact
  · exact k5_panel_021_neg_exact

#print axioms k5_actual_signed_panel_021

theorem k5_actual_signed_panel_022
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 22).p-(k5Cell 22).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (22+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 22))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 22 (by decide)
    99916435551468160640964646633022106 99916435571058536681968762886310009 99914764974959777132015078224952654 99914764994941626597027818033645221
  · rw [hScale]
    exact (k5_real_q_node_022).1
  · rw [hScale]
    exact (k5_real_q_node_022).2
  · rw [hScale]
    exact (k5_real_q_node_023).1
  · rw [hScale]
    exact (k5_real_q_node_023).2
  · exact k5_panel_022_pos_exact
  · exact k5_panel_022_neg_exact

#print axioms k5_actual_signed_panel_022

theorem k5_actual_signed_panel_023
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 23).p-(k5Cell 23).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (23+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 23))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 23 (by decide)
    99914764974959777132015078224952654 99914764994941626597027818033645221 99913061015696356643890067425889513 99913061036077495509750221441763397
  · rw [hScale]
    exact (k5_real_q_node_023).1
  · rw [hScale]
    exact (k5_real_q_node_023).2
  · rw [hScale]
    exact (k5_real_q_node_024).1
  · rw [hScale]
    exact (k5_real_q_node_024).2
  · exact k5_panel_023_pos_exact
  · exact k5_panel_023_neg_exact

#print axioms k5_actual_signed_panel_023
end GPT6HardClose
