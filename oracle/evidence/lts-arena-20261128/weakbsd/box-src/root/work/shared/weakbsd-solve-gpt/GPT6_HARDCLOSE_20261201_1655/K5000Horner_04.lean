import K5000HornerData
/-! EXACT outward-rounded positive/negative fixedpoint sparse Horner
arithmetics for eight original REAL E2605 K5000 variable-error panels.
Only kernel decide, no native_decide, no numerical oracle. -/
namespace GPT6HardClose
set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000

theorem k5_panel_032_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        99896108679319946858953237895954517 1 k5PosWeights =
       (k5Cell 32).p.toNat := by decide
theorem k5_panel_032_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        99898144750120309975135918182264059 9 k5NegWeights =
       (k5Cell 32).n.toNat := by decide
#print axioms k5_panel_032_pos_exact
#print axioms k5_panel_032_neg_exact

theorem k5_panel_033_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        99894031954207633256145832240233595 1 k5PosWeights =
       (k5Cell 33).p.toNat := by decide
theorem k5_panel_033_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        99896108703673161725633737758057204 9 k5NegWeights =
       (k5Cell 33).n.toNat := by decide
#print axioms k5_panel_033_pos_exact
#print axioms k5_panel_033_neg_exact

theorem k5_panel_034_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        99891913739069608136054949564769212 1 k5PosWeights =
       (k5Cell 34).p.toNat := by decide
theorem k5_panel_034_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        99894031979047396019409507394734862 9 k5NegWeights =
       (k5Cell 34).n.toNat := by decide
#print axioms k5_panel_034_pos_exact
#print axioms k5_panel_034_neg_exact

theorem k5_panel_035_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        99887549510210249347848581605585416 1 k5PosWeights =
       (k5Cell 35).p.toNat := by decide
theorem k5_panel_035_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        99891913764405628902523920361500640 9 k5NegWeights =
       (k5Cell 35).n.toNat := by decide
#print axioms k5_panel_035_pos_exact
#print axioms k5_panel_035_neg_exact

theorem k5_panel_036_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        99883009168886144839038495055675649 1 k5PosWeights =
       (k5Cell 36).p.toNat := by decide
theorem k5_panel_036_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        99887549536568693715559563910055525 9 k5NegWeights =
       (k5Cell 36).n.toNat := by decide
#print axioms k5_panel_036_pos_exact
#print axioms k5_panel_036_neg_exact

theorem k5_panel_037_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        99878285616826473415260222750411600 1 k5PosWeights =
       (k5Cell 37).p.toNat := by decide
theorem k5_panel_037_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        99883009196308223845058708698817768 9 k5NegWeights =
       (k5Cell 37).n.toNat := by decide
#print axioms k5_panel_037_pos_exact
#print axioms k5_panel_037_neg_exact

theorem k5_panel_038_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        99873371470363387483918461044689326 1 k5PosWeights =
       (k5Cell 38).p.toNat := by decide
theorem k5_panel_038_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        99878285645355055208692930914741454 9 k5NegWeights =
       (k5Cell 38).n.toNat := by decide
#print axioms k5_panel_038_pos_exact
#print axioms k5_panel_038_neg_exact

theorem k5_panel_039_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        99868259049015003584769796247451901 1 k5PosWeights =
       (k5Cell 39).p.toNat := by decide
theorem k5_panel_039_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        99873371500043063629999279698815049 9 k5NegWeights =
       (k5Cell 39).n.toNat := by decide
#print axioms k5_panel_039_pos_exact
#print axioms k5_panel_039_neg_exact
end GPT6HardClose
