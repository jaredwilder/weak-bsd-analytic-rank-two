import K5000HornerData
/-! EXACT outward-rounded positive/negative fixedpoint sparse Horner
arithmetics for eight original REAL E2605 K5000 variable-error panels.
Only kernel decide, no native_decide, no numerical oracle. -/
namespace GPT6HardClose
set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000

theorem k5_panel_112_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        28753063573402513557771589114725904 1 k5PosWeights =
       (k5Cell 112).p.toNat := by decide
theorem k5_panel_112_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        30896272024871607461291018823664045 9 k5NegWeights =
       (k5Cell 112).n.toNat := by decide
#print axioms k5_panel_112_pos_exact
#print axioms k5_panel_112_neg_exact

theorem k5_panel_113_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        26641045390171313599880435180722458 1 k5PosWeights =
       (k5Cell 113).p.toNat := by decide
theorem k5_panel_113_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        28753071978706177644038538486553318 9 k5NegWeights =
       (k5Cell 113).n.toNat := by decide
#print axioms k5_panel_113_pos_exact
#print axioms k5_panel_113_neg_exact

theorem k5_panel_114_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        24569165408197319777623581659117141 1 k5PosWeights =
       (k5Cell 114).p.toNat := by decide
theorem k5_panel_114_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        26641053654756589486013333414519793 9 k5NegWeights =
       (k5Cell 114).n.toNat := by decide
#print axioms k5_panel_114_pos_exact
#print axioms k5_panel_114_neg_exact

theorem k5_panel_115_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        22546411025241693751781656441806363 1 k5PosWeights =
       (k5Cell 115).p.toNat := by decide
theorem k5_panel_115_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        24569173496562040855521328120603560 9 k5NegWeights =
       (k5Cell 115).n.toNat := by decide
#print axioms k5_panel_115_pos_exact
#print axioms k5_panel_115_neg_exact

theorem k5_panel_116_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        20581668680165427960030997727909686 1 k5PosWeights =
       (k5Cell 116).p.toNat := by decide
theorem k5_panel_116_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        22546418902013460834543626960610377 9 k5NegWeights =
       (k5Cell 116).n.toNat := by decide
#print axioms k5_panel_116_pos_exact
#print axioms k5_panel_116_neg_exact

theorem k5_panel_117_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        18683580270702620373072680402263814 1 k5PosWeights =
       (k5Cell 117).p.toNat := by decide
theorem k5_panel_117_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        20581676310646939981331071573008106 9 k5NegWeights =
       (k5Cell 117).n.toNat := by decide
#print axioms k5_panel_117_pos_exact
#print axioms k5_panel_117_neg_exact

theorem k5_panel_118_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        16860390622917767150163342978736390 1 k5PosWeights =
       (k5Cell 118).p.toNat := by decide
theorem k5_panel_118_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        18683587621458232364955673936102914 9 k5NegWeights =
       (k5Cell 118).n.toNat := by decide
#print axioms k5_panel_118_pos_exact
#print axioms k5_panel_118_neg_exact

theorem k5_panel_119_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        15119789545679666725349991137961786 1 k5PosWeights =
       (k5Cell 119).p.toNat := by decide
theorem k5_panel_119_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        16860397662388936775425961001574411 9 k5NegWeights =
       (k5Cell 119).n.toNat := by decide
#print axioms k5_panel_119_pos_exact
#print axioms k5_panel_119_neg_exact
end GPT6HardClose
