import K5000HornerData
/-! EXACT outward-rounded positive/negative fixedpoint sparse Horner
arithmetics for eight original REAL E2605 K5000 variable-error panels.
Only kernel decide, no native_decide, no numerical oracle. -/
namespace GPT6HardClose
set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000

theorem k5_panel_000_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        99952935237485598504913124823725632 1 k5PosWeights =
       (k5Cell 0).p.toNat := by decide
theorem k5_panel_000_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        99957371058716215658864876725519763 9 k5NegWeights =
       (k5Cell 0).n.toNat := by decide
#print axioms k5_panel_000_pos_exact
#print axioms k5_panel_000_neg_exact

theorem k5_panel_001_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        99950055217007624821353907431402362 1 k5PosWeights =
       (k5Cell 1).p.toNat := by decide
theorem k5_panel_001_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        99952935248521210207442403409904735 9 k5NegWeights =
       (k5Cell 1).n.toNat := by decide
#print axioms k5_panel_001_pos_exact
#print axioms k5_panel_001_neg_exact

theorem k5_panel_002_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        99948037972100700285585421957258497 1 k5PosWeights =
       (k5Cell 2).p.toNat := by decide
theorem k5_panel_002_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        99950055228718366804710099588110525 9 k5NegWeights =
       (k5Cell 2).n.toNat := by decide
#print axioms k5_panel_002_pos_exact
#print axioms k5_panel_002_neg_exact

theorem k5_panel_003_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        99945939273713067735746081861749582 1 k5PosWeights =
       (k5Cell 3).p.toNat := by decide
theorem k5_panel_003_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        99948037984284310344069495069114192 9 k5NegWeights =
       (k5Cell 3).n.toNat := by decide
#print axioms k5_panel_003_pos_exact
#print axioms k5_panel_003_neg_exact

theorem k5_panel_004_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        99943755834685308625343673759333372 1 k5PosWeights =
       (k5Cell 4).p.toNat := by decide
theorem k5_panel_004_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        99945939286388629474923169548903610 9 k5NegWeights =
       (k5Cell 4).n.toNat := by decide
#print axioms k5_panel_004_pos_exact
#print axioms k5_panel_004_neg_exact

theorem k5_panel_005_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        99941484235350197519665259337072186 1 k5PosWeights =
       (k5Cell 5).p.toNat := by decide
theorem k5_panel_005_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        99943755847872674958674524474572162 9 k5NegWeights =
       (k5Cell 5).n.toNat := by decide
#print axioms k5_panel_005_pos_exact
#print axioms k5_panel_005_neg_exact

theorem k5_panel_006_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        99939120918203559430085946836128659 1 k5PosWeights =
       (k5Cell 6).p.toNat := by decide
theorem k5_panel_006_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        99941484249070021610989730554637998 9 k5NegWeights =
       (k5Cell 6).n.toNat := by decide
#print axioms k5_panel_006_pos_exact
#print axioms k5_panel_006_neg_exact

theorem k5_panel_007_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        99936662182361820423443460607836378 1 k5PosWeights =
       (k5Cell 7).p.toNat := by decide
theorem k5_panel_007_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        99939120932477326874854833215101327 9 k5NegWeights =
       (k5Cell 7).n.toNat := by decide
#print axioms k5_panel_007_pos_exact
#print axioms k5_panel_007_neg_exact
end GPT6HardClose
