import K5000HornerData
/-! EXACT outward-rounded positive/negative fixedpoint sparse Horner
arithmetics for eight original REAL E2605 K5000 variable-error panels.
Only kernel decide, no native_decide, no numerical oracle. -/
namespace GPT6HardClose
set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000

theorem k5_panel_072_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        96027496626666107315141793579869031 1 k5PosWeights =
       (k5Cell 72).p.toNat := by decide
theorem k5_panel_072_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        96395145417589120996347285912246246 9 k5NegWeights =
       (k5Cell 72).n.toNat := by decide
#print axioms k5_panel_072_pos_exact
#print axioms k5_panel_072_neg_exact

theorem k5_panel_073_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        95623212060056994876569552192151721 1 k5PosWeights =
       (k5Cell 73).p.toNat := by decide
theorem k5_panel_073_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        96027497539591137514594597030473910 9 k5NegWeights =
       (k5Cell 73).n.toNat := by decide
#print axioms k5_panel_073_pos_exact
#print axioms k5_panel_073_neg_exact

theorem k5_panel_074_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        95178825966235430560751943760570788 1 k5PosWeights =
       (k5Cell 74).p.toNat := by decide
theorem k5_panel_074_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        95623213063756463515285067272500296 9 k5NegWeights =
       (k5Cell 74).n.toNat := by decide
#print axioms k5_panel_074_pos_exact
#print axioms k5_panel_074_neg_exact

theorem k5_panel_075_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        94690586206165479245729204140539903 1 k5PosWeights =
       (k5Cell 75).p.toNat := by decide
theorem k5_panel_075_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        95178827069250812409024103709949151 9 k5NegWeights =
       (k5Cell 75).n.toNat := by decide
#print axioms k5_panel_075_pos_exact
#print axioms k5_panel_075_neg_exact

theorem k5_panel_076_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        94265705877023021296655580268810105 1 k5PosWeights =
       (k5Cell 76).p.toNat := by decide
theorem k5_panel_076_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        94690587417736535174335383163336095 9 k5NegWeights =
       (k5Cell 76).n.toNat := by decide
#print axioms k5_panel_076_pos_exact
#print axioms k5_panel_076_neg_exact

theorem k5_panel_077_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        93807950140901542179259911668765990 1 k5PosWeights =
       (k5Cell 77).p.toNat := by decide
theorem k5_panel_077_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        94265707182581999362284234232439726 9 k5NegWeights =
       (k5Cell 77).n.toNat := by decide
#print axioms k5_panel_077_pos_exact
#print axioms k5_panel_077_neg_exact

theorem k5_panel_078_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        93314965551133746099538860139150461 1 k5PosWeights =
       (k5Cell 78).p.toNat := by decide
theorem k5_panel_078_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        93807951547218148260200230740402099 9 k5NegWeights =
       (k5Cell 78).n.toNat := by decide
#print axioms k5_panel_078_pos_exact
#print axioms k5_panel_078_neg_exact

theorem k5_panel_079_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        92784262658788670938499688393027793 1 k5PosWeights =
       (k5Cell 79).p.toNat := by decide
theorem k5_panel_079_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        93314967065376298800444902055426198 9 k5NegWeights =
       (k5Cell 79).n.toNat := by decide
#print axioms k5_panel_079_pos_exact
#print axioms k5_panel_079_neg_exact
end GPT6HardClose
