import K5000HornerData
/-! EXACT outward-rounded positive/negative fixedpoint sparse Horner
arithmetics for eight original REAL E2605 K5000 variable-error panels.
Only kernel decide, no native_decide, no numerical oracle. -/
namespace GPT6HardClose
set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000

theorem k5_panel_120_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        13468752803530866347730007462177613 1 k5PosWeights =
       (k5Cell 120).p.toNat := by decide
theorem k5_panel_120_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        15119796244813737372163435790156446 9 k5NegWeights =
       (k5Cell 120).n.toNat := by decide
#print axioms k5_panel_120_pos_exact
#print axioms k5_panel_120_neg_exact

theorem k5_panel_121_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        11913387077225186884422875371266348 1 k5PosWeights =
       (k5Cell 121).p.toNat := by decide
theorem k5_panel_121_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        13468759136404565472521837614504565 9 k5NegWeights =
       (k5Cell 121).n.toNat := by decide
#print axioms k5_panel_121_pos_exact
#print axioms k5_panel_121_neg_exact

theorem k5_panel_122_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        10458784591727605928938289909394701 1 k5PosWeights =
       (k5Cell 122).p.toNat := by decide
theorem k5_panel_122_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        11913393021641517691354159362095538 9 k5NegWeights =
       (k5Cell 122).n.toNat := by decide
#print axioms k5_panel_122_pos_exact
#print axioms k5_panel_122_neg_exact

theorem k5_panel_123_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        9108893508839570114927970487546347 1 k5PosWeights =
       (k5Cell 123).p.toNat := by decide
theorem k5_panel_123_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        10458790129762735468240469423635317 9 k5NegWeights =
       (k5Cell 123).n.toNat := by decide
#print axioms k5_panel_123_pos_exact
#print axioms k5_panel_123_neg_exact

theorem k5_panel_124_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        7866410335695656586288606175492923 1 k5PosWeights =
       (k5Cell 124).p.toNat := by decide
theorem k5_panel_124_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        9108898627315143012659175993317286 9 k5NegWeights =
       (k5Cell 124).n.toNat := by decide
#print axioms k5_panel_124_pos_exact
#print axioms k5_panel_124_neg_exact

theorem k5_panel_125_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        6732700424549909524566702908418467 1 k5PosWeights =
       (k5Cell 125).p.toNat := by decide
theorem k5_panel_125_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        7866415026551965223326781027617629 9 k5NegWeights =
       (k5Cell 125).n.toNat := by decide
#print axioms k5_panel_125_pos_exact
#print axioms k5_panel_125_neg_exact

theorem k5_panel_126_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        5707752077805539518779278578649490 1 k5PosWeights =
       (k5Cell 126).p.toNat := by decide
theorem k5_panel_126_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        6732704685096775382103217059690342 9 k5NegWeights =
       (k5Cell 126).n.toNat := by decide
#print axioms k5_panel_126_pos_exact
#print axioms k5_panel_126_neg_exact

theorem k5_panel_127_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        4790168788840952962877744492292457 1 k5PosWeights =
       (k5Cell 127).p.toNat := by decide
theorem k5_panel_127_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        5707755910830794122030871613980083 9 k5NegWeights =
       (k5Cell 127).n.toNat := by decide
#print axioms k5_panel_127_pos_exact
#print axioms k5_panel_127_neg_exact
end GPT6HardClose
