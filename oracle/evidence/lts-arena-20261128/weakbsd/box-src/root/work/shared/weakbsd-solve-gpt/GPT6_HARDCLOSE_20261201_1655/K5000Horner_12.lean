import K5000HornerData
/-! EXACT outward-rounded positive/negative fixedpoint sparse Horner
arithmetics for eight original REAL E2605 K5000 variable-error panels.
Only kernel decide, no native_decide, no numerical oracle. -/
namespace GPT6HardClose
set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000

theorem k5_panel_096_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        71840931152636830782323519231177744 1 k5PosWeights =
       (k5Cell 96).p.toNat := by decide
theorem k5_panel_096_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        74115950558658037619992020357416462 9 k5NegWeights =
       (k5Cell 96).n.toNat := by decide
#print axioms k5_panel_096_pos_exact
#print axioms k5_panel_096_neg_exact

theorem k5_panel_097_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        69410157552545384986201657793922577 1 k5PosWeights =
       (k5Cell 97).p.toNat := by decide
theorem k5_panel_097_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        71840936724875138021726198481002836 9 k5NegWeights =
       (k5Cell 97).n.toNat := by decide
#print axioms k5_panel_097_pos_exact
#print axioms k5_panel_097_neg_exact

theorem k5_panel_098_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        66821806404542168873098012326555768 1 k5PosWeights =
       (k5Cell 98).p.toNat := by decide
theorem k5_panel_098_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        69410163496583965566450328440918586 9 k5NegWeights =
       (k5Cell 98).n.toNat := by decide
#print axioms k5_panel_098_pos_exact
#print axioms k5_panel_098_neg_exact

theorem k5_panel_099_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        64076024485922400085754590534705011 1 k5PosWeights =
       (k5Cell 99).p.toNat := by decide
theorem k5_panel_099_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        66821812722513661175371852232131305 9 k5NegWeights =
       (k5Cell 99).n.toNat := by decide
#print axioms k5_panel_099_pos_exact
#print axioms k5_panel_099_neg_exact

theorem k5_panel_100_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        61175323858239754706696405094013491 1 k5PosWeights =
       (k5Cell 100).p.toNat := by decide
theorem k5_panel_100_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        64076031174840366824588995663029766 9 k5NegWeights =
       (k5Cell 100).n.toNat := by decide
#print axioms k5_panel_100_pos_exact
#print axioms k5_panel_100_neg_exact

theorem k5_panel_101_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        58124999834522612871108779345070229 1 k5PosWeights =
       (k5Cell 101).p.toNat := by decide
theorem k5_panel_101_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        61175330909024389665266001043914875 9 k5NegWeights =
       (k5Cell 101).n.toNat := by decide
#print axioms k5_panel_101_pos_exact
#print axioms k5_panel_101_neg_exact

theorem k5_panel_102_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        54933550909271420275741782721374163 1 k5PosWeights =
       (k5Cell 102).p.toNat := by decide
theorem k5_panel_102_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        58125007231001098560510137547054601 9 k5NegWeights =
       (k5Cell 102).n.toNat := by decide
#print axioms k5_panel_102_pos_exact
#print axioms k5_panel_102_neg_exact

theorem k5_panel_103_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        52286783957585636735561943789844091 1 k5PosWeights =
       (k5Cell 103).p.toNat := by decide
theorem k5_panel_103_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        54933558627196672459376290847049707 9 k5NegWeights =
       (k5Cell 103).n.toNat := by decide
#print axioms k5_panel_103_pos_exact
#print axioms k5_panel_103_neg_exact
end GPT6HardClose
