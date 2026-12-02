import K5000CMTableGate
import K5000Horner_08
import K5000QNodes_08
import K5000QNodes_09
/-! For eight TRUE signed original E2605 5000-coeff panels, this
Lean proof imports both actual (q) exp certificates and kernel checked
sparse-Horner P/N arithmetic. ONLY assumption is one algebraic
K5000 CM coefficient table equality for all real q. -/
namespace GPT6HardClose
open GPT6FastHarness GPT6CM GPT6SignedBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000


theorem k5_actual_signed_panel_064
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 64).p-(k5Cell 64).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (64+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 64))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 64 (by decide)
    98350989660170653929533022708505973 98350990043710519047479635068591330 98180929480060287725193311141597635 98180929902787080799663881277607541
  · rw [hScale]
    exact (k5_real_q_node_064).1
  · rw [hScale]
    exact (k5_real_q_node_064).2
  · rw [hScale]
    exact (k5_real_q_node_065).1
  · rw [hScale]
    exact (k5_real_q_node_065).2
  · exact k5_panel_064_pos_exact
  · exact k5_panel_064_neg_exact

#print axioms k5_actual_signed_panel_064

theorem k5_actual_signed_panel_065
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 65).p-(k5Cell 65).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (65+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 65))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 65 (by decide)
    98180929480060287725193311141597635 98180929902787080799663881277607541 97993510833657399624049736083520486 97993511299491001404084365256113789
  · rw [hScale]
    exact (k5_real_q_node_065).1
  · rw [hScale]
    exact (k5_real_q_node_065).2
  · rw [hScale]
    exact (k5_real_q_node_066).1
  · rw [hScale]
    exact (k5_real_q_node_066).2
  · exact k5_panel_065_pos_exact
  · exact k5_panel_065_neg_exact

#print axioms k5_actual_signed_panel_065

theorem k5_actual_signed_panel_066
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 66).p-(k5Cell 66).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (66+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 66))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 66 (by decide)
    97993510833657399624049736083520486 97993511299491001404084365256113789 97787001034550061499189114788928112 97787001547784134273044502721042818
  · rw [hScale]
    exact (k5_real_q_node_066).1
  · rw [hScale]
    exact (k5_real_q_node_066).2
  · rw [hScale]
    exact (k5_real_q_node_067).1
  · rw [hScale]
    exact (k5_real_q_node_067).2
  · exact k5_panel_066_pos_exact
  · exact k5_panel_066_neg_exact

#print axioms k5_actual_signed_panel_066

theorem k5_actual_signed_panel_067
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 67).p-(k5Cell 67).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (67+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 67))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 67 (by decide)
    97787001034550061499189114788928112 97787001547784134273044502721042818 97559502988200769314881845972062671 97559503553534360920407122126310300
  · rw [hScale]
    exact (k5_real_q_node_067).1
  · rw [hScale]
    exact (k5_real_q_node_067).2
  · rw [hScale]
    exact (k5_real_q_node_068).1
  · rw [hScale]
    exact (k5_real_q_node_068).2
  · exact k5_panel_067_pos_exact
  · exact k5_panel_067_neg_exact

#print axioms k5_actual_signed_panel_067

theorem k5_actual_signed_panel_068
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 68).p-(k5Cell 68).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (68+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 68))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 68 (by decide)
    97559502988200769314881845972062671 97559503553534360920407122126310300 97308941475492302720527246684424135 97308942098063206382668046980487503
  · rw [hScale]
    exact (k5_real_q_node_068).1
  · rw [hScale]
    exact (k5_real_q_node_068).2
  · rw [hScale]
    exact (k5_real_q_node_069).1
  · rw [hScale]
    exact (k5_real_q_node_069).2
  · exact k5_panel_068_pos_exact
  · exact k5_panel_068_neg_exact

#print axioms k5_actual_signed_panel_068

theorem k5_actual_signed_panel_069
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 69).p-(k5Cell 69).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (69+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 69))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 69 (by decide)
    97308941475492302720527246684424135 97308942098063206382668046980487503 97033048720336633708262779292116438 97033049405756372627286389815821947
  · rw [hScale]
    exact (k5_real_q_node_069).1
  · rw [hScale]
    exact (k5_real_q_node_069).2
  · rw [hScale]
    exact (k5_real_q_node_070).1
  · rw [hScale]
    exact (k5_real_q_node_070).2
  · exact k5_panel_069_pos_exact
  · exact k5_panel_069_neg_exact

#print axioms k5_actual_signed_panel_069

theorem k5_actual_signed_panel_070
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 70).p-(k5Cell 70).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (70+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 70))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 70 (by decide)
    97033048720336633708262779292116438 97033049405756372627286389815821947 96729349311907403503960058961282834 96729350066297634139027988963478553
  · rw [hScale]
    exact (k5_real_q_node_070).1
  · rw [hScale]
    exact (k5_real_q_node_070).2
  · rw [hScale]
    exact (k5_real_q_node_071).1
  · rw [hScale]
    exact (k5_real_q_node_071).2
  · exact k5_panel_070_pos_exact
  · exact k5_panel_070_neg_exact

#print axioms k5_actual_signed_panel_070

theorem k5_actual_signed_panel_071
    (hTable:ExactK5000CMCoefficientTable) :
    (((k5Cell 71).p-(k5Cell 71).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (71+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node 71))^n) := by
  have hScale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  apply k5_signed_panel_of_exact_CM_table hTable 71 (by decide)
    96729349311907403503960058961282834 96729350066297634139027988963478553 96395144587559086770030836070666970 96395145417589120996347285912246246
  · rw [hScale]
    exact (k5_real_q_node_071).1
  · rw [hScale]
    exact (k5_real_q_node_071).2
  · rw [hScale]
    exact (k5_real_q_node_072).1
  · rw [hScale]
    exact (k5_real_q_node_072).2
  · exact k5_panel_071_pos_exact
  · exact k5_panel_071_neg_exact

#print axioms k5_actual_signed_panel_071
end GPT6HardClose
