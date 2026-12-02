import K5000CMTableGate
import K5000Horner_06
import K5000QNodes_06
import K5000QNodes_07
/-! For eight TRUE signed original E2605 5000-coeff panels, this
Lean proof imports both actual (q) exp certificates and kernel checked
sparse-Horner P/N arithmetic. ONLY assumption is one algebraic
K5000 CM coefficient table equality for all real q. -/
namespace GPT6HardClose
open GPT6FastHarness GPT6CM GPT6SignedBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000


theorem k5_actual_signed_panel_048
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 48).p-(k5Cell 48).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (48+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 48))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 48 (by decide)
    99800392513003150079725369166398531 99800392559770810745401163461320933 99779640111692859364190424286000599 99779640163317398725388484503609940
  · rw [hScale]
    exact (k5_real_q_node_048).1
  · rw [hScale]
    exact (k5_real_q_node_048).2
  · rw [hScale]
    exact (k5_real_q_node_049).1
  · rw [hScale]
    exact (k5_real_q_node_049).2
  · exact k5_panel_048_pos_exact
  · exact k5_panel_048_neg_exact

#print axioms k5_actual_signed_panel_048

theorem k5_actual_signed_panel_049
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 49).p-(k5Cell 49).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (49+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 49))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 49 (by decide)
    99779640111692859364190424286000599 99779640163317398725388484503609940 99746917247799375422690570727051785 99746917307080296254530749196716052
  · rw [hScale]
    exact (k5_real_q_node_049).1
  · rw [hScale]
    exact (k5_real_q_node_049).2
  · rw [hScale]
    exact (k5_real_q_node_050).1
  · rw [hScale]
    exact (k5_real_q_node_050).2
  · exact k5_panel_049_pos_exact
  · exact k5_panel_049_neg_exact

#print axioms k5_actual_signed_panel_049

theorem k5_actual_signed_panel_050
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 50).p-(k5Cell 50).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (50+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 50))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 50 (by decide)
    99746917247799375422690570727051785 99746917307080296254530749196716052 99703537675866657829171790761540761 99703537745293498222383951976830526
  · rw [hScale]
    exact (k5_real_q_node_050).1
  · rw [hScale]
    exact (k5_real_q_node_050).2
  · rw [hScale]
    exact (k5_real_q_node_051).1
  · rw [hScale]
    exact (k5_real_q_node_051).2
  · exact k5_panel_050_pos_exact
  · exact k5_panel_050_neg_exact

#print axioms k5_actual_signed_panel_050

theorem k5_actual_signed_panel_051
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 51).p-(k5Cell 51).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (51+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 51))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 51 (by decide)
    99703537675866657829171790761540761 99703537745293498222383951976830526 99645802620437538157363359018594485 99645802703360993099221295733878146
  · rw [hScale]
    exact (k5_real_q_node_051).1
  · rw [hScale]
    exact (k5_real_q_node_051).2
  · rw [hScale]
    exact (k5_real_q_node_052).1
  · rw [hScale]
    exact (k5_real_q_node_052).2
  · exact k5_panel_051_pos_exact
  · exact k5_panel_051_neg_exact

#print axioms k5_actual_signed_panel_051

theorem k5_actual_signed_panel_052
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 52).p-(k5Cell 52).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (52+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 52))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 52 (by decide)
    99645802620437538157363359018594485 99645802703360993099221295733878146 99585127603397508318473849313246712 99585127700496392009580302255342778
  · rw [hScale]
    exact (k5_real_q_node_052).1
  · rw [hScale]
    exact (k5_real_q_node_052).2
  · rw [hScale]
    exact (k5_real_q_node_053).1
  · rw [hScale]
    exact (k5_real_q_node_053).2
  · exact k5_panel_052_pos_exact
  · exact k5_panel_052_neg_exact

#print axioms k5_actual_signed_panel_052

theorem k5_actual_signed_panel_053
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 53).p-(k5Cell 53).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (53+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 53))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 53 (by decide)
    99585127603397508318473849313246712 99585127700496392009580302255342778 99514084151669656816278009176311163 99514084265355314200050438611730794
  · rw [hScale]
    exact (k5_real_q_node_053).1
  · rw [hScale]
    exact (k5_real_q_node_053).2
  · rw [hScale]
    exact (k5_real_q_node_054).1
  · rw [hScale]
    exact (k5_real_q_node_054).2
  · exact k5_panel_053_pos_exact
  · exact k5_panel_053_neg_exact

#print axioms k5_actual_signed_panel_053

theorem k5_actual_signed_panel_054
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 54).p-(k5Cell 54).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (54+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 54))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 54 (by decide)
    99514084151669656816278009176311163 99514084265355314200050438611730794 99442037341382054979126196416668788 99442037471876595566151161859963960
  · rw [hScale]
    exact (k5_real_q_node_054).1
  · rw [hScale]
    exact (k5_real_q_node_054).2
  · rw [hScale]
    exact (k5_real_q_node_055).1
  · rw [hScale]
    exact (k5_real_q_node_055).2
  · exact k5_panel_054_pos_exact
  · exact k5_panel_054_neg_exact

#print axioms k5_actual_signed_panel_054

theorem k5_actual_signed_panel_055
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 55).p-(k5Cell 55).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (55+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 55))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 55 (by decide)
    99442037341382054979126196416668788 99442037471876595566151161859963960 99359342571517387517703685657124153 99359342721289943344188506596415809
  · rw [hScale]
    exact (k5_real_q_node_055).1
  · rw [hScale]
    exact (k5_real_q_node_055).2
  · rw [hScale]
    exact (k5_real_q_node_056).1
  · rw [hScale]
    exact (k5_real_q_node_056).2
  · exact k5_panel_055_pos_exact
  · exact k5_panel_055_neg_exact

#print axioms k5_actual_signed_panel_055
end GPT6HardClose
