import K5000CMTableGate
import K5000Horner_01
import K5000QNodes_01
import K5000QNodes_02
/-! For eight TRUE signed original E2605 5000-coeff panels, this
Lean proof imports both actual (q) exp certificates and kernel checked
sparse-Horner P/N arithmetic. ONLY assumption is one algebraic
K5000 CM coefficient table equality for all real q. -/
namespace GPT6HardClose
open GPT6FastHarness GPT6CM GPT6SignedBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000


theorem k5_actual_signed_panel_008
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 8).p-(k5Cell 8).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (8+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 8))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 8 (by decide)
    99936662182361820423443460607836378 99936662197211882717811684115663658 99935395835285019110632414650157988 99935395850431890714946095695612427
  · rw [hScale]
    exact (k5_real_q_node_008).1
  · rw [hScale]
    exact (k5_real_q_node_008).2
  · rw [hScale]
    exact (k5_real_q_node_009).1
  · rw [hScale]
    exact (k5_real_q_node_009).2
  · exact k5_panel_008_pos_exact
  · exact k5_panel_008_neg_exact

#print axioms k5_actual_signed_panel_008

theorem k5_actual_signed_panel_009
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 9).p-(k5Cell 9).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (9+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 9))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 9 (by decide)
    99935395835285019110632414650157988 99935395850431890714946095695612427 99934104177797797758796667979316930 99934104193247407107598338999031506
  · rw [hScale]
    exact (k5_real_q_node_009).1
  · rw [hScale]
    exact (k5_real_q_node_009).2
  · rw [hScale]
    exact (k5_real_q_node_010).1
  · rw [hScale]
    exact (k5_real_q_node_010).2
  · exact k5_panel_009_pos_exact
  · exact k5_panel_009_neg_exact

#print axioms k5_actual_signed_panel_009

theorem k5_actual_signed_panel_010
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 10).p-(k5Cell 10).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (10+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 10))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 10 (by decide)
    99934104177797797758796667979316930 99934104193247407107598338999031506 99932786704359582728555792052847456 99932786720117976512068311291177205
  · rw [hScale]
    exact (k5_real_q_node_010).1
  · rw [hScale]
    exact (k5_real_q_node_010).2
  · rw [hScale]
    exact (k5_real_q_node_011).1
  · rw [hScale]
    exact (k5_real_q_node_011).2
  · exact k5_panel_010_pos_exact
  · exact k5_panel_010_neg_exact

#print axioms k5_actual_signed_panel_010

theorem k5_actual_signed_panel_011
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 11).p-(k5Cell 11).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (11+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 11))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 11 (by decide)
    99932786704359582728555792052847456 99932786720117976512068311291177205 99931442899345947747145798069095332 99931442915419293263749900490427960
  · rw [hScale]
    exact (k5_real_q_node_011).1
  · rw [hScale]
    exact (k5_real_q_node_011).2
  · rw [hScale]
    exact (k5_real_q_node_012).1
  · rw [hScale]
    exact (k5_real_q_node_012).2
  · exact k5_panel_011_pos_exact
  · exact k5_panel_011_neg_exact

#print axioms k5_actual_signed_panel_011

theorem k5_actual_signed_panel_012
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 12).p-(k5Cell 12).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (12+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 12))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 12 (by decide)
    99931442899345947747145798069095332 99931442915419293263749900490427960 99930072236848025160385099913313758 99930072253242612715636587984160629
  · rw [hScale]
    exact (k5_real_q_node_012).1
  · rw [hScale]
    exact (k5_real_q_node_012).2
  · rw [hScale]
    exact (k5_real_q_node_013).1
  · rw [hScale]
    exact (k5_real_q_node_013).2
  · exact k5_panel_012_pos_exact
  · exact k5_panel_012_neg_exact

#print axioms k5_actual_signed_panel_012

theorem k5_actual_signed_panel_013
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 13).p-(k5Cell 13).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (13+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 13))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 13 (by decide)
    99930072236848025160385099913313758 99930072253242612715636587984160629 99928674180467949326253588081097857 99928674197190194679350390626495912
  · rw [hScale]
    exact (k5_real_q_node_013).1
  · rw [hScale]
    exact (k5_real_q_node_013).2
  · rw [hScale]
    exact (k5_real_q_node_014).1
  · rw [hScale]
    exact (k5_real_q_node_014).2
  · exact k5_panel_013_pos_exact
  · exact k5_panel_013_neg_exact

#print axioms k5_actual_signed_panel_013

theorem k5_actual_signed_panel_014
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 14).p-(k5Cell 14).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (14+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 14))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 14 (by decide)
    99928674180467949326253588081097857 99928674197190194679350390626495912 99927248183110254564030850339542082 99927248200166701422657553623538561
  · rw [hScale]
    exact (k5_real_q_node_014).1
  · rw [hScale]
    exact (k5_real_q_node_014).2
  · rw [hScale]
    exact (k5_real_q_node_015).1
  · rw [hScale]
    exact (k5_real_q_node_015).2
  · exact k5_panel_014_pos_exact
  · exact k5_panel_014_neg_exact

#print axioms k5_actual_signed_panel_014

theorem k5_actual_signed_panel_015
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 15).p-(k5Cell 15).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (15+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 15))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 15 (by decide)
    99927248183110254564030850339542082 99927248200166701422657553623538561 99925793686769148592580921789741008 99925793704166471157076067091632756
  · rw [hScale]
    exact (k5_real_q_node_015).1
  · rw [hScale]
    exact (k5_real_q_node_015).2
  · rw [hScale]
    exact (k5_real_q_node_016).1
  · rw [hScale]
    exact (k5_real_q_node_016).2
  · exact k5_panel_015_pos_exact
  · exact k5_panel_015_neg_exact

#print axioms k5_actual_signed_panel_015
end GPT6HardClose
