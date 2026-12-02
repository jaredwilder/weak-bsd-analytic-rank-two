import K5000HornerData
/-! EXACT outward-rounded positive/negative fixedpoint sparse Horner
arithmetics for eight original REAL E2605 K5000 variable-error panels.
Only kernel decide, no native_decide, no numerical oracle. -/
namespace GPT6HardClose
set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000

theorem k5_panel_080_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        92213213926131224606392128633518898 1 k5PosWeights =
       (k5Cell 80).p.toNat := by decide
theorem k5_panel_080_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        92784264288531784085357706644615671 9 k5NegWeights =
       (k5Cell 80).n.toNat := by decide
#print axioms k5_panel_080_pos_exact
#print axioms k5_panel_080_neg_exact

theorem k5_panel_081_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        91599052821824796558482600186048018 1 k5PosWeights =
       (k5Cell 81).p.toNat := by decide
theorem k5_panel_081_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        92213215679360362716326400804997806 9 k5NegWeights =
       (k5Cell 81).n.toNat := by decide
#print axioms k5_panel_081_pos_exact
#print axioms k5_panel_081_neg_exact

theorem k5_panel_082_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        90938874374427409510739757997391194 1 k5PosWeights =
       (k5Cell 82).p.toNat := by decide
theorem k5_panel_082_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        91599054706936941069666557793473504 9 k5NegWeights =
       (k5Cell 82).n.toNat := by decide
#print axioms k5_panel_082_pos_exact
#print axioms k5_panel_082_neg_exact

theorem k5_panel_083_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        90229637501340148331799938160726079 1 k5PosWeights =
       (k5Cell 83).p.toNat := by decide
theorem k5_panel_083_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        90938876400226958559481693126343019 9 k5NegWeights =
       (k5Cell 83).n.toNat := by decide
#print axioms k5_panel_083_pos_exact
#print axioms k5_panel_083_neg_exact

theorem k5_panel_084_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        89468169474381151412141425480640538 1 k5PosWeights =
       (k5Cell 84).p.toNat := by decide
theorem k5_panel_084_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        90229639677029047465205077568665253 9 k5NegWeights =
       (k5Cell 84).n.toNat := by decide
#print axioms k5_panel_084_pos_exact
#print axioms k5_panel_084_neg_exact

theorem k5_panel_085_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        88651172930228332226789900041312785 1 k5PosWeights =
       (k5Cell 85).p.toNat := by decide
theorem k5_panel_085_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        89468171809542117550496239308927868 9 k5NegWeights =
       (k5Cell 85).n.toNat := by decide
#print axioms k5_panel_085_pos_exact
#print axioms k5_panel_085_neg_exact

theorem k5_panel_086_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        87775235883493144654522490380821010 1 k5PosWeights =
       (k5Cell 86).p.toNat := by decide
theorem k5_panel_086_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        88651175434799889823498129959486890 9 k5NegWeights =
       (k5Cell 86).n.toNat := by decide
#print axioms k5_panel_086_pos_exact
#print axioms k5_panel_086_neg_exact

theorem k5_panel_087_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        86836845251220948223052336365368819 1 k5PosWeights =
       (k5Cell 87).p.toNat := by decide
theorem k5_panel_087_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        87775238567735043584958696397821679 9 k5NegWeights =
       (k5Cell 87).n.toNat := by decide
#print axioms k5_panel_087_pos_exact
#print axioms k5_panel_087_neg_exact
end GPT6HardClose
