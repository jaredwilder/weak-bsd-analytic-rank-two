import K5000CMTableGate
import K5000Horner_04
import K5000QNodes_04
import K5000QNodes_05
/-! For eight TRUE signed original E2605 5000-coeff panels, this
Lean proof imports both actual (q) exp certificates and kernel checked
sparse-Horner P/N arithmetic. ONLY assumption is one algebraic
K5000 CM coefficient table equality for all real q. -/
namespace GPT6HardClose
open GPT6FastHarness GPT6CM GPT6SignedBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000


theorem k5_actual_signed_panel_032
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 32).p-(k5Cell 32).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (32+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 32))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 32 (by decide)
    99898144726244122499471229019810003 99898144750120309975135918182264059 99896108679319946858953237895954517 99896108703673161725633737758057204
  · rw [hScale]
    exact (k5_real_q_node_032).1
  · rw [hScale]
    exact (k5_real_q_node_032).2
  · rw [hScale]
    exact (k5_real_q_node_033).1
  · rw [hScale]
    exact (k5_real_q_node_033).2
  · exact k5_panel_032_pos_exact
  · exact k5_panel_032_neg_exact

#print axioms k5_actual_signed_panel_032

theorem k5_actual_signed_panel_033
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 33).p-(k5Cell 33).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (33+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 33))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 33 (by decide)
    99896108679319946858953237895954517 99896108703673161725633737758057204 99894031954207633256145832240233595 99894031979047396019409507394734862
  · rw [hScale]
    exact (k5_real_q_node_033).1
  · rw [hScale]
    exact (k5_real_q_node_033).2
  · rw [hScale]
    exact (k5_real_q_node_034).1
  · rw [hScale]
    exact (k5_real_q_node_034).2
  · exact k5_panel_033_pos_exact
  · exact k5_panel_033_neg_exact

#print axioms k5_actual_signed_panel_033

theorem k5_actual_signed_panel_034
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 34).p-(k5Cell 34).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (34+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 34))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 34 (by decide)
    99894031954207633256145832240233595 99894031979047396019409507394734862 99891913739069608136054949564769212 99891913764405628902523920361500640
  · rw [hScale]
    exact (k5_real_q_node_034).1
  · rw [hScale]
    exact (k5_real_q_node_034).2
  · rw [hScale]
    exact (k5_real_q_node_035).1
  · rw [hScale]
    exact (k5_real_q_node_035).2
  · exact k5_panel_034_pos_exact
  · exact k5_panel_034_neg_exact

#print axioms k5_actual_signed_panel_034

theorem k5_actual_signed_panel_035
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 35).p-(k5Cell 35).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (35+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 35))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 35 (by decide)
    99891913739069608136054949564769212 99891913764405628902523920361500640 99887549510210249347848581605585416 99887549536568693715559563910055525
  · rw [hScale]
    exact (k5_real_q_node_035).1
  · rw [hScale]
    exact (k5_real_q_node_035).2
  · rw [hScale]
    exact (k5_real_q_node_036).1
  · rw [hScale]
    exact (k5_real_q_node_036).2
  · exact k5_panel_035_pos_exact
  · exact k5_panel_035_neg_exact

#print axioms k5_actual_signed_panel_035

theorem k5_actual_signed_panel_036
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 36).p-(k5Cell 36).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (36+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 36))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 36 (by decide)
    99887549510210249347848581605585416 99887549536568693715559563910055525 99883009168886144839038495055675649 99883009196308223845058708698817768
  · rw [hScale]
    exact (k5_real_q_node_036).1
  · rw [hScale]
    exact (k5_real_q_node_036).2
  · rw [hScale]
    exact (k5_real_q_node_037).1
  · rw [hScale]
    exact (k5_real_q_node_037).2
  · exact k5_panel_036_pos_exact
  · exact k5_panel_036_neg_exact

#print axioms k5_actual_signed_panel_036

theorem k5_actual_signed_panel_037
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 37).p-(k5Cell 37).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (37+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 37))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 37 (by decide)
    99883009168886144839038495055675649 99883009196308223845058708698817768 99878285616826473415260222750411600 99878285645355055208692930914741454
  · rw [hScale]
    exact (k5_real_q_node_037).1
  · rw [hScale]
    exact (k5_real_q_node_037).2
  · rw [hScale]
    exact (k5_real_q_node_038).1
  · rw [hScale]
    exact (k5_real_q_node_038).2
  · exact k5_panel_037_pos_exact
  · exact k5_panel_037_neg_exact

#print axioms k5_actual_signed_panel_037

theorem k5_actual_signed_panel_038
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 38).p-(k5Cell 38).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (38+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 38))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 38 (by decide)
    99878285616826473415260222750411600 99878285645355055208692930914741454 99873371470363387483918461044689326 99873371500043063629999279698815049
  · rw [hScale]
    exact (k5_real_q_node_038).1
  · rw [hScale]
    exact (k5_real_q_node_038).2
  · rw [hScale]
    exact (k5_real_q_node_039).1
  · rw [hScale]
    exact (k5_real_q_node_039).2
  · exact k5_panel_038_pos_exact
  · exact k5_panel_038_neg_exact

#print axioms k5_actual_signed_panel_038

theorem k5_actual_signed_panel_039
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 39).p-(k5Cell 39).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (39+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 39))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 39 (by decide)
    99873371470363387483918461044689326 99873371500043063629999279698815049 99868259049015003584769796247451901 99868259079892157994737045388134918
  · rw [hScale]
    exact (k5_real_q_node_039).1
  · rw [hScale]
    exact (k5_real_q_node_039).2
  · rw [hScale]
    exact (k5_real_q_node_040).1
  · rw [hScale]
    exact (k5_real_q_node_040).2
  · exact k5_panel_039_pos_exact
  · exact k5_panel_039_neg_exact

#print axioms k5_actual_signed_panel_039
end GPT6HardClose
