import K5000HornerData
/-! EXACT outward-rounded positive/negative fixedpoint sparse Horner
arithmetics for eight original REAL E2605 K5000 variable-error panels.
Only kernel decide, no native_decide, no numerical oracle. -/
namespace GPT6HardClose
set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000

theorem k5_panel_088_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        85832404448808940760196926957260983 1 k5PosWeights =
       (k5Cell 88).p.toNat := by decide
theorem k5_panel_088_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        86836848125668380806222464833303383 9 k5NegWeights =
       (k5Cell 88).n.toNat := by decide
#print axioms k5_panel_088_pos_exact
#print axioms k5_panel_088_neg_exact

theorem k5_panel_089_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        84758255666819544834643274542901730 1 k5PosWeights =
       (k5Cell 89).p.toNat := by decide
theorem k5_panel_089_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        85832407524213825195575479583222904 9 k5NegWeights =
       (k5Cell 89).n.toNat := by decide
#print axioms k5_panel_089_pos_exact
#print axioms k5_panel_089_neg_exact

theorem k5_panel_090_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        83311918648451257011346716800397062 1 k5PosWeights =
       (k5Cell 90).p.toNat := by decide
theorem k5_panel_090_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        84758258954077000638944353131774404 9 k5NegWeights =
       (k5Cell 90).n.toNat := by decide
#print axioms k5_panel_090_pos_exact
#print axioms k5_panel_090_neg_exact

theorem k5_panel_091_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        81743696204127880013776151029137589 1 k5PosWeights =
       (k5Cell 91).p.toNat := by decide
theorem k5_panel_091_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        83311922215916123187705326865855017 9 k5NegWeights =
       (k5Cell 91).n.toNat := by decide
#print axioms k5_panel_091_pos_exact
#print axioms k5_panel_091_neg_exact

theorem k5_panel_092_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        80046517367316252715517148815970185 1 k5PosWeights =
       (k5Cell 92).p.toNat := by decide
theorem k5_panel_092_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        81743700068755910549840028649181153 9 k5NegWeights =
       (k5Cell 92).n.toNat := by decide
#print axioms k5_panel_092_pos_exact
#print axioms k5_panel_092_neg_exact

theorem k5_panel_093_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        78213594464761616335477416009611615 1 k5PosWeights =
       (k5Cell 93).p.toNat := by decide
theorem k5_panel_093_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        80046521545588455608868443667247256 9 k5NegWeights =
       (k5Cell 93).n.toNat := by decide
#print axioms k5_panel_093_pos_exact
#print axioms k5_panel_093_neg_exact

theorem k5_panel_094_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        76238611063077796076951778090316026 1 k5PosWeights =
       (k5Cell 94).p.toNat := by decide
theorem k5_panel_094_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        78213598972278823841668359263048625 9 k5NegWeights =
       (k5Cell 94).n.toNat := by decide
#print axioms k5_panel_094_pos_exact
#print axioms k5_panel_094_neg_exact

theorem k5_panel_095_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        74115945351886515287674186518940566 1 k5PosWeights =
       (k5Cell 95).p.toNat := by decide
theorem k5_panel_095_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        76238615914074547627500058584061074 9 k5NegWeights =
       (k5Cell 95).n.toNat := by decide
#print axioms k5_panel_095_pos_exact
#print axioms k5_panel_095_neg_exact
end GPT6HardClose
