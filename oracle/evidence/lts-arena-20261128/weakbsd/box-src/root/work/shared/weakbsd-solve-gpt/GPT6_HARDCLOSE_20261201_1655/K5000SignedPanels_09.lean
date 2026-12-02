import K5000CMTableGate
import K5000Horner_09
import K5000QNodes_09
import K5000QNodes_10
/-! For eight TRUE signed original E2605 5000-coeff panels, this
Lean proof imports both actual (q) exp certificates and kernel checked
sparse-Horner P/N arithmetic. ONLY assumption is one algebraic
K5000 CM coefficient table equality for all real q. -/
namespace GPT6HardClose
open GPT6FastHarness GPT6CM GPT6SignedBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000


theorem k5_actual_signed_panel_072
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 72).p-(k5Cell 72).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (72+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 72))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 72 (by decide)
    96395144587559086770030836070666970 96395145417589120996347285912246246 96027496626666107315141793579869031 96027497539591137514594597030473910
  · rw [hScale]
    exact (k5_real_q_node_072).1
  · rw [hScale]
    exact (k5_real_q_node_072).2
  · rw [hScale]
    exact (k5_real_q_node_073).1
  · rw [hScale]
    exact (k5_real_q_node_073).2
  · exact k5_panel_072_pos_exact
  · exact k5_panel_072_neg_exact

#print axioms k5_actual_signed_panel_072

theorem k5_actual_signed_panel_073
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 73).p-(k5Cell 73).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (73+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 73))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 73 (by decide)
    96027496626666107315141793579869031 96027497539591137514594597030473910 95623212060056994876569552192151721 95623213063756463515285067272500296
  · rw [hScale]
    exact (k5_real_q_node_073).1
  · rw [hScale]
    exact (k5_real_q_node_073).2
  · rw [hScale]
    exact (k5_real_q_node_074).1
  · rw [hScale]
    exact (k5_real_q_node_074).2
  · exact k5_panel_073_pos_exact
  · exact k5_panel_073_neg_exact

#print axioms k5_actual_signed_panel_073

theorem k5_actual_signed_panel_074
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 74).p-(k5Cell 74).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (74+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 74))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 74 (by decide)
    95623212060056994876569552192151721 95623213063756463515285067272500296 95178825966235430560751943760570788 95178827069250812409024103709949151
  · rw [hScale]
    exact (k5_real_q_node_074).1
  · rw [hScale]
    exact (k5_real_q_node_074).2
  · rw [hScale]
    exact (k5_real_q_node_075).1
  · rw [hScale]
    exact (k5_real_q_node_075).2
  · exact k5_panel_074_pos_exact
  · exact k5_panel_074_neg_exact

#print axioms k5_actual_signed_panel_074

theorem k5_actual_signed_panel_075
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 75).p-(k5Cell 75).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (75+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 75))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 75 (by decide)
    95178825966235430560751943760570788 95178827069250812409024103709949151 94690586206165479245729204140539903 94690587417736535174335383163336095
  · rw [hScale]
    exact (k5_real_q_node_075).1
  · rw [hScale]
    exact (k5_real_q_node_075).2
  · rw [hScale]
    exact (k5_real_q_node_076).1
  · rw [hScale]
    exact (k5_real_q_node_076).2
  · exact k5_panel_075_pos_exact
  · exact k5_panel_075_neg_exact

#print axioms k5_actual_signed_panel_075

theorem k5_actual_signed_panel_076
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 76).p-(k5Cell 76).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (76+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 76))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 76 (by decide)
    94690586206165479245729204140539903 94690587417736535174335383163336095 94265705877023021296655580268810105 94265707182581999362284234232439726
  · rw [hScale]
    exact (k5_real_q_node_076).1
  · rw [hScale]
    exact (k5_real_q_node_076).2
  · rw [hScale]
    exact (k5_real_q_node_077).1
  · rw [hScale]
    exact (k5_real_q_node_077).2
  · exact k5_panel_076_pos_exact
  · exact k5_panel_076_neg_exact

#print axioms k5_actual_signed_panel_076

theorem k5_actual_signed_panel_077
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 77).p-(k5Cell 77).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (77+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 77))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 77 (by decide)
    94265705877023021296655580268810105 94265707182581999362284234232439726 93807950140901542179259911668765990 93807951547218148260200230740402099
  · rw [hScale]
    exact (k5_real_q_node_077).1
  · rw [hScale]
    exact (k5_real_q_node_077).2
  · rw [hScale]
    exact (k5_real_q_node_078).1
  · rw [hScale]
    exact (k5_real_q_node_078).2
  · exact k5_panel_077_pos_exact
  · exact k5_panel_077_neg_exact

#print axioms k5_actual_signed_panel_077

theorem k5_actual_signed_panel_078
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 78).p-(k5Cell 78).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (78+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 78))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 78 (by decide)
    93807950140901542179259911668765990 93807951547218148260200230740402099 93314965551133746099538860139150461 93314967065376298800444902055426198
  · rw [hScale]
    exact (k5_real_q_node_078).1
  · rw [hScale]
    exact (k5_real_q_node_078).2
  · rw [hScale]
    exact (k5_real_q_node_079).1
  · rw [hScale]
    exact (k5_real_q_node_079).2
  · exact k5_panel_078_pos_exact
  · exact k5_panel_078_neg_exact

#print axioms k5_actual_signed_panel_078

theorem k5_actual_signed_panel_079
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 79).p-(k5Cell 79).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (79+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 79))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 79 (by decide)
    93314965551133746099538860139150461 93314967065376298800444902055426198 92784262658788670938499688393027793 92784264288531784085357706644615671
  · rw [hScale]
    exact (k5_real_q_node_079).1
  · rw [hScale]
    exact (k5_real_q_node_079).2
  · rw [hScale]
    exact (k5_real_q_node_080).1
  · rw [hScale]
    exact (k5_real_q_node_080).2
  · exact k5_panel_079_pos_exact
  · exact k5_panel_079_neg_exact

#print axioms k5_actual_signed_panel_079
end GPT6HardClose
