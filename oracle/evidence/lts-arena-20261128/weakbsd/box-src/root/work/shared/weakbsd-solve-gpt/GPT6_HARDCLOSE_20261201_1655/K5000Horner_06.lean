import K5000HornerData
/-! EXACT outward-rounded positive/negative fixedpoint sparse Horner
arithmetics for eight original REAL E2605 K5000 variable-error panels.
Only kernel decide, no native_decide, no numerical oracle. -/
namespace GPT6HardClose
set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000

theorem k5_panel_048_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        99779640111692859364190424286000599 1 k5PosWeights =
       (k5Cell 48).p.toNat := by decide
theorem k5_panel_048_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        99800392559770810745401163461320933 9 k5NegWeights =
       (k5Cell 48).n.toNat := by decide
#print axioms k5_panel_048_pos_exact
#print axioms k5_panel_048_neg_exact

theorem k5_panel_049_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        99746917247799375422690570727051785 1 k5PosWeights =
       (k5Cell 49).p.toNat := by decide
theorem k5_panel_049_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        99779640163317398725388484503609940 9 k5NegWeights =
       (k5Cell 49).n.toNat := by decide
#print axioms k5_panel_049_pos_exact
#print axioms k5_panel_049_neg_exact

theorem k5_panel_050_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        99703537675866657829171790761540761 1 k5PosWeights =
       (k5Cell 50).p.toNat := by decide
theorem k5_panel_050_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        99746917307080296254530749196716052 9 k5NegWeights =
       (k5Cell 50).n.toNat := by decide
#print axioms k5_panel_050_pos_exact
#print axioms k5_panel_050_neg_exact

theorem k5_panel_051_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        99645802620437538157363359018594485 1 k5PosWeights =
       (k5Cell 51).p.toNat := by decide
theorem k5_panel_051_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        99703537745293498222383951976830526 9 k5NegWeights =
       (k5Cell 51).n.toNat := by decide
#print axioms k5_panel_051_pos_exact
#print axioms k5_panel_051_neg_exact

theorem k5_panel_052_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        99585127603397508318473849313246712 1 k5PosWeights =
       (k5Cell 52).p.toNat := by decide
theorem k5_panel_052_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        99645802703360993099221295733878146 9 k5NegWeights =
       (k5Cell 52).n.toNat := by decide
#print axioms k5_panel_052_pos_exact
#print axioms k5_panel_052_neg_exact

theorem k5_panel_053_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        99514084151669656816278009176311163 1 k5PosWeights =
       (k5Cell 53).p.toNat := by decide
theorem k5_panel_053_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        99585127700496392009580302255342778 9 k5NegWeights =
       (k5Cell 53).n.toNat := by decide
#print axioms k5_panel_053_pos_exact
#print axioms k5_panel_053_neg_exact

theorem k5_panel_054_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        99442037341382054979126196416668788 1 k5PosWeights =
       (k5Cell 54).p.toNat := by decide
theorem k5_panel_054_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        99514084265355314200050438611730794 9 k5NegWeights =
       (k5Cell 54).n.toNat := by decide
#print axioms k5_panel_054_pos_exact
#print axioms k5_panel_054_neg_exact

theorem k5_panel_055_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        99359342571517387517703685657124153 1 k5PosWeights =
       (k5Cell 55).p.toNat := by decide
theorem k5_panel_055_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        99442037471876595566151161859963960 9 k5NegWeights =
       (k5Cell 55).n.toNat := by decide
#print axioms k5_panel_055_pos_exact
#print axioms k5_panel_055_neg_exact
end GPT6HardClose
