import K5000HornerData
/-! EXACT outward-rounded positive/negative fixedpoint sparse Horner
arithmetics for eight original REAL E2605 K5000 variable-error panels.
Only kernel decide, no native_decide, no numerical oracle. -/
namespace GPT6HardClose
set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000

theorem k5_panel_104_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        49565371851062049827937708316160885 1 k5PosWeights =
       (k5Cell 104).p.toNat := by decide
theorem k5_panel_104_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        52286791909203764118632551830282576 9 k5NegWeights =
       (k5Cell 104).n.toNat := by decide
#print axioms k5_panel_104_pos_exact
#print axioms k5_panel_104_neg_exact

theorem k5_panel_105_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        46779035503561789113781466737346850 1 k5PosWeights =
       (k5Cell 105).p.toNat := by decide
theorem k5_panel_105_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        49565380010169328351501607138434962 9 k5NegWeights =
       (k5Cell 105).n.toNat := by decide
#print axioms k5_panel_105_pos_exact
#print axioms k5_panel_105_neg_exact

theorem k5_panel_106_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        43939273927197548616796428073095870 1 k5PosWeights =
       (k5Cell 106).p.toNat := by decide
theorem k5_panel_106_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        46779043838765683231644866986321954 9 k5NegWeights =
       (k5Cell 106).n.toNat := by decide
#print axioms k5_panel_106_pos_exact
#print axioms k5_panel_106_neg_exact

theorem k5_panel_107_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        41059387573258800272173072066584867 1 k5PosWeights =
       (k5Cell 107).p.toNat := by decide
theorem k5_panel_107_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        43939282401784325873800187708189727 9 k5NegWeights =
       (k5Cell 107).n.toNat := by decide
#print axioms k5_panel_107_pos_exact
#print axioms k5_panel_107_neg_exact

theorem k5_panel_108_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        38154452145151894993802500316344850 1 k5PosWeights =
       (k5Cell 108).p.toNat := by decide
theorem k5_panel_108_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        41059396145192686335400749483365680 9 k5NegWeights =
       (k5Cell 108).n.toNat := by decide
#print axioms k5_panel_108_pos_exact
#print axioms k5_panel_108_neg_exact

theorem k5_panel_109_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        35241232666408418119569097896591776 1 k5PosWeights =
       (k5Cell 109).p.toNat := by decide
theorem k5_panel_109_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        38154460767236064852332037505185629 9 k5NegWeights =
       (k5Cell 109).n.toNat := by decide
#print axioms k5_panel_109_pos_exact
#print axioms k5_panel_109_neg_exact

theorem k5_panel_110_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        33061838026768621350772685307058825 1 k5PosWeights =
       (k5Cell 110).p.toNat := by decide
theorem k5_panel_110_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        35241241286637713043257195789450117 9 k5NegWeights =
       (k5Cell 110).n.toNat := by decide
#print axioms k5_panel_110_pos_exact
#print axioms k5_panel_110_neg_exact

theorem k5_panel_111_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        30896263513986552432150102676986237 1 k5PosWeights =
       (k5Cell 111).p.toNat := by decide
theorem k5_panel_111_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        33061846608901603649244866436768701 9 k5NegWeights =
       (k5Cell 111).n.toNat := by decide
#print axioms k5_panel_111_pos_exact
#print axioms k5_panel_111_neg_exact
end GPT6HardClose
