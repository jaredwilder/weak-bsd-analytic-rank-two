import K5000CMTableGate
import K5000Horner_07
import K5000QNodes_07
import K5000QNodes_08
/-! For eight TRUE signed original E2605 5000-coeff panels, this
Lean proof imports both actual (q) exp certificates and kernel checked
sparse-Horner P/N arithmetic. ONLY assumption is one algebraic
K5000 CM coefficient table equality for all real q. -/
namespace GPT6HardClose
open GPT6FastHarness GPT6CM GPT6SignedBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000


theorem k5_actual_signed_panel_056
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 56).p-(k5Cell 56).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (56+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 56))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 56 (by decide)
    99359342571517387517703685657124153 99359342721289943344188506596415809 99264437136388920294054016774865478 99264437308266178990596418435982376
  · rw [hScale]
    exact (k5_real_q_node_056).1
  · rw [hScale]
    exact (k5_real_q_node_056).2
  · rw [hScale]
    exact (k5_real_q_node_057).1
  · rw [hScale]
    exact (k5_real_q_node_057).2
  · exact k5_panel_056_pos_exact
  · exact k5_panel_056_neg_exact

#print axioms k5_actual_signed_panel_056

theorem k5_actual_signed_panel_057
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 57).p-(k5Cell 57).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (57+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 57))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 57 (by decide)
    99264437136388920294054016774865478 99264437308266178990596418435982376 99172021934523434869224104981910863 99172022127904938387754176930562549
  · rw [hScale]
    exact (k5_real_q_node_057).1
  · rw [hScale]
    exact (k5_real_q_node_057).2
  · rw [hScale]
    exact (k5_real_q_node_058).1
  · rw [hScale]
    exact (k5_real_q_node_058).2
  · exact k5_panel_057_pos_exact
  · exact k5_panel_057_neg_exact

#print axioms k5_actual_signed_panel_057

theorem k5_actual_signed_panel_058
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 58).p-(k5Cell 58).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (58+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 58))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 58 (by decide)
    99172021934523434869224104981910863 99172022127904938387754176930562549 99068050408729084287770302814489083 99068050626279747600007445367020884
  · rw [hScale]
    exact (k5_real_q_node_058).1
  · rw [hScale]
    exact (k5_real_q_node_058).2
  · rw [hScale]
    exact (k5_real_q_node_059).1
  · rw [hScale]
    exact (k5_real_q_node_059).2
  · exact k5_panel_058_pos_exact
  · exact k5_panel_058_neg_exact

#print axioms k5_actual_signed_panel_058

theorem k5_actual_signed_panel_059
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 59).p-(k5Cell 59).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (59+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 59))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 59 (by decide)
    99068050408729084287770302814489083 99068050626279747600007445367020884 98951092076937678594517823564056499 98951092321645819511542895469580813
  · rw [hScale]
    exact (k5_real_q_node_059).1
  · rw [hScale]
    exact (k5_real_q_node_059).2
  · rw [hScale]
    exact (k5_real_q_node_060).1
  · rw [hScale]
    exact (k5_real_q_node_060).2
  · exact k5_panel_059_pos_exact
  · exact k5_panel_059_neg_exact

#print axioms k5_actual_signed_panel_059

theorem k5_actual_signed_panel_060
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 60).p-(k5Cell 60).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (60+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 60))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 60 (by decide)
    98951092076937678594517823564056499 98951092321645819511542895469580813 98819543299726047170356640148111705 98819543574940792772448838249738101
  · rw [hScale]
    exact (k5_real_q_node_060).1
  · rw [hScale]
    exact (k5_real_q_node_060).2
  · rw [hScale]
    exact (k5_real_q_node_061).1
  · rw [hScale]
    exact (k5_real_q_node_061).2
  · exact k5_panel_060_pos_exact
  · exact k5_panel_060_neg_exact

#print axioms k5_actual_signed_panel_060

theorem k5_actual_signed_panel_061
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 61).p-(k5Cell 61).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (61+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 61))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 61 (by decide)
    98819543299726047170356640148111705 98819543574940792772448838249738101 98671607371742053165007472151244948 98671607681214572363746121194209612
  · rw [hScale]
    exact (k5_real_q_node_061).1
  · rw [hScale]
    exact (k5_real_q_node_061).2
  · rw [hScale]
    exact (k5_real_q_node_062).1
  · rw [hScale]
    exact (k5_real_q_node_062).2
  · exact k5_panel_061_pos_exact
  · exact k5_panel_061_neg_exact

#print axioms k5_actual_signed_panel_061

theorem k5_actual_signed_panel_062
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 62).p-(k5Cell 62).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (62+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 62))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 62 (by decide)
    98671607371742053165007472151244948 98671607681214572363746121194209612 98505272610474529072284348580548904 98505272958403341851622438367083716
  · rw [hScale]
    exact (k5_real_q_node_062).1
  · rw [hScale]
    exact (k5_real_q_node_062).2
  · rw [hScale]
    exact (k5_real_q_node_063).1
  · rw [hScale]
    exact (k5_real_q_node_063).2
  · exact k5_panel_062_pos_exact
  · exact k5_panel_062_neg_exact

#print axioms k5_actual_signed_panel_062

theorem k5_actual_signed_panel_063
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 63).p-(k5Cell 63).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (63+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 63))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 63 (by decide)
    98505272610474529072284348580548904 98505272958403341851622438367083716 98350989660170653929533022708505973 98350990043710519047479635068591330
  · rw [hScale]
    exact (k5_real_q_node_063).1
  · rw [hScale]
    exact (k5_real_q_node_063).2
  · rw [hScale]
    exact (k5_real_q_node_064).1
  · rw [hScale]
    exact (k5_real_q_node_064).2
  · exact k5_panel_063_pos_exact
  · exact k5_panel_063_neg_exact

#print axioms k5_actual_signed_panel_063
end GPT6HardClose
