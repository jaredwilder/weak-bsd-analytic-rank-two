import K5000CMTableGate
import K5000Horner_15
import K5000QNodes_15
import K5000QNodes_16
/-! For eight TRUE signed original E2605 5000-coeff panels, this
Lean proof imports both actual (q) exp certificates and kernel checked
sparse-Horner P/N arithmetic. ONLY assumption is one algebraic
K5000 CM coefficient table equality for all real q. -/
namespace GPT6HardClose
open GPT6FastHarness GPT6CM GPT6SignedBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000


theorem k5_actual_signed_panel_120
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 120).p-(k5Cell 120).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (120+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 120))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 120 (by decide)
    15119789545679666725349991137961786 15119796244813737372163435790156446 13468752803530866347730007462177613 13468759136404565472521837614504565
  · rw [hScale]
    exact (k5_real_q_node_120).1
  · rw [hScale]
    exact (k5_real_q_node_120).2
  · rw [hScale]
    exact (k5_real_q_node_121).1
  · rw [hScale]
    exact (k5_real_q_node_121).2
  · exact k5_panel_120_pos_exact
  · exact k5_panel_120_neg_exact

#print axioms k5_actual_signed_panel_120

theorem k5_actual_signed_panel_121
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 121).p-(k5Cell 121).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (121+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 121))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 121 (by decide)
    13468752803530866347730007462177613 13468759136404565472521837614504565 11913387077225186884422875371266348 11913393021641517691354159362095538
  · rw [hScale]
    exact (k5_real_q_node_121).1
  · rw [hScale]
    exact (k5_real_q_node_121).2
  · rw [hScale]
    exact (k5_real_q_node_122).1
  · rw [hScale]
    exact (k5_real_q_node_122).2
  · exact k5_panel_121_pos_exact
  · exact k5_panel_121_neg_exact

#print axioms k5_actual_signed_panel_121

theorem k5_actual_signed_panel_122
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 122).p-(k5Cell 122).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (122+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 122))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 122 (by decide)
    11913387077225186884422875371266348 11913393021641517691354159362095538 10458784591727605928938289909394701 10458790129762735468240469423635317
  · rw [hScale]
    exact (k5_real_q_node_122).1
  · rw [hScale]
    exact (k5_real_q_node_122).2
  · rw [hScale]
    exact (k5_real_q_node_123).1
  · rw [hScale]
    exact (k5_real_q_node_123).2
  · exact k5_panel_122_pos_exact
  · exact k5_panel_122_neg_exact

#print axioms k5_actual_signed_panel_122

theorem k5_actual_signed_panel_123
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 123).p-(k5Cell 123).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (123+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 123))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 123 (by decide)
    10458784591727605928938289909394701 10458790129762735468240469423635317 9108893508839570114927970487546347 9108898627315143012659175993317286
  · rw [hScale]
    exact (k5_real_q_node_123).1
  · rw [hScale]
    exact (k5_real_q_node_123).2
  · rw [hScale]
    exact (k5_real_q_node_124).1
  · rw [hScale]
    exact (k5_real_q_node_124).2
  · exact k5_panel_123_pos_exact
  · exact k5_panel_123_neg_exact

#print axioms k5_actual_signed_panel_123

theorem k5_actual_signed_panel_124
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 124).p-(k5Cell 124).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (124+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 124))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 124 (by decide)
    9108893508839570114927970487546347 9108898627315143012659175993317286 7866410335695656586288606175492923 7866415026551965223326781027617629
  · rw [hScale]
    exact (k5_real_q_node_124).1
  · rw [hScale]
    exact (k5_real_q_node_124).2
  · rw [hScale]
    exact (k5_real_q_node_125).1
  · rw [hScale]
    exact (k5_real_q_node_125).2
  · exact k5_panel_124_pos_exact
  · exact k5_panel_124_neg_exact

#print axioms k5_actual_signed_panel_124

theorem k5_actual_signed_panel_125
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 125).p-(k5Cell 125).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (125+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 125))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 125 (by decide)
    7866410335695656586288606175492923 7866415026551965223326781027617629 6732700424549909524566702908418467 6732704685096775382103217059690342
  · rw [hScale]
    exact (k5_real_q_node_125).1
  · rw [hScale]
    exact (k5_real_q_node_125).2
  · rw [hScale]
    exact (k5_real_q_node_126).1
  · rw [hScale]
    exact (k5_real_q_node_126).2
  · exact k5_panel_125_pos_exact
  · exact k5_panel_125_neg_exact

#print axioms k5_actual_signed_panel_125

theorem k5_actual_signed_panel_126
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 126).p-(k5Cell 126).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (126+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 126))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 126 (by decide)
    6732700424549909524566702908418467 6732704685096775382103217059690342 5707752077805539518779278578649490 5707755910830794122030871613980083
  · rw [hScale]
    exact (k5_real_q_node_126).1
  · rw [hScale]
    exact (k5_real_q_node_126).2
  · rw [hScale]
    exact (k5_real_q_node_127).1
  · rw [hScale]
    exact (k5_real_q_node_127).2
  · exact k5_panel_126_pos_exact
  · exact k5_panel_126_neg_exact

#print axioms k5_actual_signed_panel_126

theorem k5_actual_signed_panel_127
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 127).p-(k5Cell 127).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (127+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 127))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 127 (by decide)
    5707752077805539518779278578649490 5707755910830794122030871613980083 4790168788840952962877744492292457 4790172202561143504159696646694407
  · rw [hScale]
    exact (k5_real_q_node_127).1
  · rw [hScale]
    exact (k5_real_q_node_127).2
  · rw [hScale]
    exact (k5_real_q_node_128).1
  · rw [hScale]
    exact (k5_real_q_node_128).2
  · exact k5_panel_127_pos_exact
  · exact k5_panel_127_neg_exact

#print axioms k5_actual_signed_panel_127
end GPT6HardClose
