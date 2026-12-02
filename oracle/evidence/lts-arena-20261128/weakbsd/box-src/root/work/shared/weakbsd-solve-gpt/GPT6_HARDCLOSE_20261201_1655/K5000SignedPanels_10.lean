import K5000CMTableGate
import K5000Horner_10
import K5000QNodes_10
import K5000QNodes_11
/-! For eight TRUE signed original E2605 5000-coeff panels, this
Lean proof imports both actual (q) exp certificates and kernel checked
sparse-Horner P/N arithmetic. ONLY assumption is one algebraic
K5000 CM coefficient table equality for all real q. -/
namespace GPT6HardClose
open GPT6FastHarness GPT6CM GPT6SignedBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000


theorem k5_actual_signed_panel_080
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 80).p-(k5Cell 80).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (80+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 80))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 80 (by decide)
    92784262658788670938499688393027793 92784264288531784085357706644615671 92213213926131224606392128633518898 92213215679360362716326400804997806
  · rw [hScale]
    exact (k5_real_q_node_080).1
  · rw [hScale]
    exact (k5_real_q_node_080).2
  · rw [hScale]
    exact (k5_real_q_node_081).1
  · rw [hScale]
    exact (k5_real_q_node_081).2
  · exact k5_panel_080_pos_exact
  · exact k5_panel_080_neg_exact

#print axioms k5_actual_signed_panel_080

theorem k5_actual_signed_panel_081
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 81).p-(k5Cell 81).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (81+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 81))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 81 (by decide)
    92213213926131224606392128633518898 92213215679360362716326400804997806 91599052821824796558482600186048018 91599054706936941069666557793473504
  · rw [hScale]
    exact (k5_real_q_node_081).1
  · rw [hScale]
    exact (k5_real_q_node_081).2
  · rw [hScale]
    exact (k5_real_q_node_082).1
  · rw [hScale]
    exact (k5_real_q_node_082).2
  · exact k5_panel_081_pos_exact
  · exact k5_panel_081_neg_exact

#print axioms k5_actual_signed_panel_081

theorem k5_actual_signed_panel_082
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 82).p-(k5Cell 82).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (82+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 82))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 82 (by decide)
    91599052821824796558482600186048018 91599054706936941069666557793473504 90938874374427409510739757997391194 90938876400226958559481693126343019
  · rw [hScale]
    exact (k5_real_q_node_082).1
  · rw [hScale]
    exact (k5_real_q_node_082).2
  · rw [hScale]
    exact (k5_real_q_node_083).1
  · rw [hScale]
    exact (k5_real_q_node_083).2
  · exact k5_panel_082_pos_exact
  · exact k5_panel_082_neg_exact

#print axioms k5_actual_signed_panel_082

theorem k5_actual_signed_panel_083
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 83).p-(k5Cell 83).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (83+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 83))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 83 (by decide)
    90938874374427409510739757997391194 90938876400226958559481693126343019 90229637501340148331799938160726079 90229639677029047465205077568665253
  · rw [hScale]
    exact (k5_real_q_node_083).1
  · rw [hScale]
    exact (k5_real_q_node_083).2
  · rw [hScale]
    exact (k5_real_q_node_084).1
  · rw [hScale]
    exact (k5_real_q_node_084).2
  · exact k5_panel_083_pos_exact
  · exact k5_panel_083_neg_exact

#print axioms k5_actual_signed_panel_083

theorem k5_actual_signed_panel_084
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 84).p-(k5Cell 84).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (84+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 84))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 84 (by decide)
    90229637501340148331799938160726079 90229639677029047465205077568665253 89468169474381151412141425480640538 89468171809542117550496239308927868
  · rw [hScale]
    exact (k5_real_q_node_084).1
  · rw [hScale]
    exact (k5_real_q_node_084).2
  · rw [hScale]
    exact (k5_real_q_node_085).1
  · rw [hScale]
    exact (k5_real_q_node_085).2
  · exact k5_panel_084_pos_exact
  · exact k5_panel_084_neg_exact

#print axioms k5_actual_signed_panel_084

theorem k5_actual_signed_panel_085
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 85).p-(k5Cell 85).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (85+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 85))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 85 (by decide)
    89468169474381151412141425480640538 89468171809542117550496239308927868 88651172930228332226789900041312785 88651175434799889823498129959486890
  · rw [hScale]
    exact (k5_real_q_node_085).1
  · rw [hScale]
    exact (k5_real_q_node_085).2
  · rw [hScale]
    exact (k5_real_q_node_086).1
  · rw [hScale]
    exact (k5_real_q_node_086).2
  · exact k5_panel_085_pos_exact
  · exact k5_panel_085_neg_exact

#print axioms k5_actual_signed_panel_085

theorem k5_actual_signed_panel_086
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 86).p-(k5Cell 86).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (86+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 86))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 86 (by decide)
    88651172930228332226789900041312785 88651175434799889823498129959486890 87775235883493144654522490380821010 87775238567735043584958696397821679
  · rw [hScale]
    exact (k5_real_q_node_086).1
  · rw [hScale]
    exact (k5_real_q_node_086).2
  · rw [hScale]
    exact (k5_real_q_node_087).1
  · rw [hScale]
    exact (k5_real_q_node_087).2
  · exact k5_panel_086_pos_exact
  · exact k5_panel_086_neg_exact

#print axioms k5_actual_signed_panel_086

theorem k5_actual_signed_panel_087
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 87).p-(k5Cell 87).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (87+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 87))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 87 (by decide)
    87775235883493144654522490380821010 87775238567735043584958696397821679 86836845251220948223052336365368819 86836848125668380806222464833303383
  · rw [hScale]
    exact (k5_real_q_node_087).1
  · rw [hScale]
    exact (k5_real_q_node_087).2
  · rw [hScale]
    exact (k5_real_q_node_088).1
  · rw [hScale]
    exact (k5_real_q_node_088).2
  · exact k5_panel_087_pos_exact
  · exact k5_panel_087_neg_exact

#print axioms k5_actual_signed_panel_087
end GPT6HardClose
