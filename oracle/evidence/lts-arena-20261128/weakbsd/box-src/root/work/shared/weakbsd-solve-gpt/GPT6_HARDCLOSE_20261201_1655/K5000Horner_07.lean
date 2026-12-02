import K5000HornerData
/-! EXACT outward-rounded positive/negative fixedpoint sparse Horner
arithmetics for eight original REAL E2605 K5000 variable-error panels.
Only kernel decide, no native_decide, no numerical oracle. -/
namespace GPT6HardClose
set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000

theorem k5_panel_056_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        99264437136388920294054016774865478 1 k5PosWeights =
       (k5Cell 56).p.toNat := by decide
theorem k5_panel_056_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        99359342721289943344188506596415809 9 k5NegWeights =
       (k5Cell 56).n.toNat := by decide
#print axioms k5_panel_056_pos_exact
#print axioms k5_panel_056_neg_exact

theorem k5_panel_057_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        99172021934523434869224104981910863 1 k5PosWeights =
       (k5Cell 57).p.toNat := by decide
theorem k5_panel_057_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        99264437308266178990596418435982376 9 k5NegWeights =
       (k5Cell 57).n.toNat := by decide
#print axioms k5_panel_057_pos_exact
#print axioms k5_panel_057_neg_exact

theorem k5_panel_058_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        99068050408729084287770302814489083 1 k5PosWeights =
       (k5Cell 58).p.toNat := by decide
theorem k5_panel_058_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        99172022127904938387754176930562549 9 k5NegWeights =
       (k5Cell 58).n.toNat := by decide
#print axioms k5_panel_058_pos_exact
#print axioms k5_panel_058_neg_exact

theorem k5_panel_059_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        98951092076937678594517823564056499 1 k5PosWeights =
       (k5Cell 59).p.toNat := by decide
theorem k5_panel_059_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        99068050626279747600007445367020884 9 k5NegWeights =
       (k5Cell 59).n.toNat := by decide
#print axioms k5_panel_059_pos_exact
#print axioms k5_panel_059_neg_exact

theorem k5_panel_060_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        98819543299726047170356640148111705 1 k5PosWeights =
       (k5Cell 60).p.toNat := by decide
theorem k5_panel_060_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        98951092321645819511542895469580813 9 k5NegWeights =
       (k5Cell 60).n.toNat := by decide
#print axioms k5_panel_060_pos_exact
#print axioms k5_panel_060_neg_exact

theorem k5_panel_061_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        98671607371742053165007472151244948 1 k5PosWeights =
       (k5Cell 61).p.toNat := by decide
theorem k5_panel_061_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        98819543574940792772448838249738101 9 k5NegWeights =
       (k5Cell 61).n.toNat := by decide
#print axioms k5_panel_061_pos_exact
#print axioms k5_panel_061_neg_exact

theorem k5_panel_062_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        98505272610474529072284348580548904 1 k5PosWeights =
       (k5Cell 62).p.toNat := by decide
theorem k5_panel_062_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        98671607681214572363746121194209612 9 k5NegWeights =
       (k5Cell 62).n.toNat := by decide
#print axioms k5_panel_062_pos_exact
#print axioms k5_panel_062_neg_exact

theorem k5_panel_063_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        98350989660170653929533022708505973 1 k5PosWeights =
       (k5Cell 63).p.toNat := by decide
theorem k5_panel_063_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        98505272958403341851622438367083716 9 k5NegWeights =
       (k5Cell 63).n.toNat := by decide
#print axioms k5_panel_063_pos_exact
#print axioms k5_panel_063_neg_exact
end GPT6HardClose
