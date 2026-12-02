import K5000HornerData
/-! EXACT outward-rounded positive/negative fixedpoint sparse Horner
arithmetics for eight original REAL E2605 K5000 variable-error panels.
Only kernel decide, no native_decide, no numerical oracle. -/
namespace GPT6HardClose
set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000

theorem k5_panel_024_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        99911323007184803089743916189043937 1 k5PosWeights =
       (k5Cell 24).p.toNat := by decide
theorem k5_panel_024_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        99913061036077495509750221441763397 9 k5NegWeights =
       (k5Cell 24).n.toNat := by decide
#print axioms k5_panel_024_pos_exact
#print axioms k5_panel_024_neg_exact

theorem k5_panel_025_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        99909550269649072203831825291961681 1 k5PosWeights =
       (k5Cell 25).p.toNat := by decide
theorem k5_panel_025_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        99911323027973203108123911592656584 9 k5NegWeights =
       (k5Cell 25).n.toNat := by decide
#print axioms k5_panel_025_pos_exact
#print axioms k5_panel_025_neg_exact

theorem k5_panel_026_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        99907742109766405981459846463415207 1 k5PosWeights =
       (k5Cell 26).p.toNat := by decide
theorem k5_panel_026_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        99909550290852863994750367172991258 9 k5NegWeights =
       (k5Cell 26).n.toNat := by decide
#print axioms k5_panel_026_pos_exact
#print axioms k5_panel_026_neg_exact

theorem k5_panel_027_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        99905897820398368184289489477778706 1 k5PosWeights =
       (k5Cell 27).p.toNat := by decide
theorem k5_panel_027_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        99907742131393882187778001515470266 9 k5NegWeights =
       (k5Cell 27).n.toNat := by decide
#print axioms k5_panel_027_pos_exact
#print axioms k5_panel_027_neg_exact

theorem k5_panel_028_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        99904016680316580010764066171455842 1 k5PosWeights =
       (k5Cell 28).p.toNat := by decide
theorem k5_panel_028_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        99905897842457986688374135934960425 9 k5NegWeights =
       (k5Cell 28).n.toNat := by decide
#print axioms k5_panel_028_pos_exact
#print axioms k5_panel_028_neg_exact

theorem k5_panel_029_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        99902097953923053137351596763234462 1 k5PosWeights =
       (k5Cell 29).p.toNat := by decide
theorem k5_panel_029_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        99904016702816967214524873325746453 9 k5NegWeights =
       (k5Cell 29).n.toNat := by decide
#print axioms k5_panel_029_pos_exact
#print axioms k5_panel_029_neg_exact

theorem k5_panel_030_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        99900140890965015409325535389762257 1 k5PosWeights =
       (k5Cell 30).p.toNat := by decide
theorem k5_panel_030_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        99902097976873007306880323770863737 9 k5NegWeights =
       (k5Cell 30).n.toNat := by decide
#print axioms k5_panel_030_pos_exact
#print axioms k5_panel_030_neg_exact

theorem k5_panel_031_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        99898144726244122499471229019810003 1 k5PosWeights =
       (k5Cell 31).p.toNat := by decide
theorem k5_panel_031_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        99900140914373510085389457822624020 9 k5NegWeights =
       (k5Cell 31).n.toNat := by decide
#print axioms k5_panel_031_pos_exact
#print axioms k5_panel_031_neg_exact
end GPT6HardClose
