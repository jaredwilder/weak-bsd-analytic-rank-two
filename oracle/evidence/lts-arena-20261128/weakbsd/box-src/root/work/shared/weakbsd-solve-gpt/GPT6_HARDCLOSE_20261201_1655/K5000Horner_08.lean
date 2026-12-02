import K5000HornerData
/-! EXACT outward-rounded positive/negative fixedpoint sparse Horner
arithmetics for eight original REAL E2605 K5000 variable-error panels.
Only kernel decide, no native_decide, no numerical oracle. -/
namespace GPT6HardClose
set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000

theorem k5_panel_064_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        98180929480060287725193311141597635 1 k5PosWeights =
       (k5Cell 64).p.toNat := by decide
theorem k5_panel_064_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        98350990043710519047479635068591330 9 k5NegWeights =
       (k5Cell 64).n.toNat := by decide
#print axioms k5_panel_064_pos_exact
#print axioms k5_panel_064_neg_exact

theorem k5_panel_065_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        97993510833657399624049736083520486 1 k5PosWeights =
       (k5Cell 65).p.toNat := by decide
theorem k5_panel_065_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        98180929902787080799663881277607541 9 k5NegWeights =
       (k5Cell 65).n.toNat := by decide
#print axioms k5_panel_065_pos_exact
#print axioms k5_panel_065_neg_exact

theorem k5_panel_066_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        97787001034550061499189114788928112 1 k5PosWeights =
       (k5Cell 66).p.toNat := by decide
theorem k5_panel_066_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        97993511299491001404084365256113789 9 k5NegWeights =
       (k5Cell 66).n.toNat := by decide
#print axioms k5_panel_066_pos_exact
#print axioms k5_panel_066_neg_exact

theorem k5_panel_067_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        97559502988200769314881845972062671 1 k5PosWeights =
       (k5Cell 67).p.toNat := by decide
theorem k5_panel_067_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        97787001547784134273044502721042818 9 k5NegWeights =
       (k5Cell 67).n.toNat := by decide
#print axioms k5_panel_067_pos_exact
#print axioms k5_panel_067_neg_exact

theorem k5_panel_068_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        97308941475492302720527246684424135 1 k5PosWeights =
       (k5Cell 68).p.toNat := by decide
theorem k5_panel_068_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        97559503553534360920407122126310300 9 k5NegWeights =
       (k5Cell 68).n.toNat := by decide
#print axioms k5_panel_068_pos_exact
#print axioms k5_panel_068_neg_exact

theorem k5_panel_069_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        97033048720336633708262779292116438 1 k5PosWeights =
       (k5Cell 69).p.toNat := by decide
theorem k5_panel_069_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        97308942098063206382668046980487503 9 k5NegWeights =
       (k5Cell 69).n.toNat := by decide
#print axioms k5_panel_069_pos_exact
#print axioms k5_panel_069_neg_exact

theorem k5_panel_070_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        96729349311907403503960058961282834 1 k5PosWeights =
       (k5Cell 70).p.toNat := by decide
theorem k5_panel_070_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        97033049405756372627286389815821947 9 k5NegWeights =
       (k5Cell 70).n.toNat := by decide
#print axioms k5_panel_070_pos_exact
#print axioms k5_panel_070_neg_exact

theorem k5_panel_071_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        96395144587559086770030836070666970 1 k5PosWeights =
       (k5Cell 71).p.toNat := by decide
theorem k5_panel_071_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        96729350066297634139027988963478553 9 k5NegWeights =
       (k5Cell 71).n.toNat := by decide
#print axioms k5_panel_071_pos_exact
#print axioms k5_panel_071_neg_exact
end GPT6HardClose
