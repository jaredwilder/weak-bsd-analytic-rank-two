import K5000HornerData
/-! EXACT outward-rounded positive/negative fixedpoint sparse Horner
arithmetics for eight original REAL E2605 K5000 variable-error panels.
Only kernel decide, no native_decide, no numerical oracle. -/
namespace GPT6HardClose
set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000

theorem k5_panel_040_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        99862940363616443106397449931955643 1 k5PosWeights =
       (k5Cell 40).p.toNat := by decide
theorem k5_panel_040_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        99868259079892157994737045388134918 9 k5NegWeights =
       (k5Cell 40).n.toNat := by decide
#print axioms k5_panel_040_pos_exact
#print axioms k5_panel_040_neg_exact

theorem k5_panel_041_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        99857407103981428301252713767489406 1 k5PosWeights =
       (k5Cell 41).p.toNat := by decide
theorem k5_panel_041_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        99862940395739323694870251083555938 9 k5NegWeights =
       (k5Cell 41).n.toNat := by decide
#print axioms k5_panel_041_pos_exact
#print axioms k5_panel_041_neg_exact

theorem k5_panel_042_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        99851650626076294570094402528451394 1 k5PosWeights =
       (k5Cell 42).p.toNat := by decide
theorem k5_panel_042_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        99857407137400221476603969149950145 9 k5NegWeights =
       (k5Cell 42).n.toNat := by decide
#print axioms k5_panel_042_pos_exact
#print axioms k5_panel_042_neg_exact

theorem k5_panel_043_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        99845661938687614946062287605616081 1 k5PosWeights =
       (k5Cell 43).p.toNat := by decide
theorem k5_panel_043_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        99851650660843202667181687398232383 9 k5NegWeights =
       (k5Cell 43).n.toNat := by decide
#print axioms k5_panel_043_pos_exact
#print axioms k5_panel_043_neg_exact

theorem k5_panel_044_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        99836222954518300776240226444119629 1 k5PosWeights =
       (k5Cell 44).p.toNat := by decide
theorem k5_panel_044_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        99845661974856936714680619282879179 9 k5NegWeights =
       (k5Cell 44).n.toNat := by decide
#print axioms k5_panel_044_pos_exact
#print axioms k5_panel_044_neg_exact

theorem k5_panel_045_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        99826207204922800545546679675864454 1 k5PosWeights =
       (k5Cell 45).p.toNat := by decide
theorem k5_panel_045_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        99836222992897845810133340972073607 9 k5NegWeights =
       (k5Cell 45).n.toNat := by decide
#print axioms k5_panel_045_pos_exact
#print axioms k5_panel_045_neg_exact

theorem k5_panel_046_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        99815579510256551576292808192298850 1 k5PosWeights =
       (k5Cell 46).p.toNat := by decide
theorem k5_panel_046_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        99826207245647394797840088431747361 9 k5NegWeights =
       (k5Cell 46).n.toNat := by decide
#print axioms k5_panel_046_pos_exact
#print axioms k5_panel_046_neg_exact

theorem k5_panel_047_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        99800392513003150079725369166398531 1 k5PosWeights =
       (k5Cell 47).p.toNat := by decide
theorem k5_panel_047_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        99815579553469215798931568423269700 9 k5NegWeights =
       (k5Cell 47).n.toNat := by decide
#print axioms k5_panel_047_pos_exact
#print axioms k5_panel_047_neg_exact
end GPT6HardClose
