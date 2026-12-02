import K5000HornerData
/-! EXACT outward-rounded positive/negative fixedpoint sparse Horner
arithmetics for eight original REAL E2605 K5000 variable-error panels.
Only kernel decide, no native_decide, no numerical oracle. -/
namespace GPT6HardClose
set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000

theorem k5_panel_008_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        99935395835285019110632414650157988 1 k5PosWeights =
       (k5Cell 8).p.toNat := by decide
theorem k5_panel_008_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        99936662197211882717811684115663658 9 k5NegWeights =
       (k5Cell 8).n.toNat := by decide
#print axioms k5_panel_008_pos_exact
#print axioms k5_panel_008_neg_exact

theorem k5_panel_009_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        99934104177797797758796667979316930 1 k5PosWeights =
       (k5Cell 9).p.toNat := by decide
theorem k5_panel_009_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        99935395850431890714946095695612427 9 k5NegWeights =
       (k5Cell 9).n.toNat := by decide
#print axioms k5_panel_009_pos_exact
#print axioms k5_panel_009_neg_exact

theorem k5_panel_010_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        99932786704359582728555792052847456 1 k5PosWeights =
       (k5Cell 10).p.toNat := by decide
theorem k5_panel_010_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        99934104193247407107598338999031506 9 k5NegWeights =
       (k5Cell 10).n.toNat := by decide
#print axioms k5_panel_010_pos_exact
#print axioms k5_panel_010_neg_exact

theorem k5_panel_011_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        99931442899345947747145798069095332 1 k5PosWeights =
       (k5Cell 11).p.toNat := by decide
theorem k5_panel_011_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        99932786720117976512068311291177205 9 k5NegWeights =
       (k5Cell 11).n.toNat := by decide
#print axioms k5_panel_011_pos_exact
#print axioms k5_panel_011_neg_exact

theorem k5_panel_012_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        99930072236848025160385099913313758 1 k5PosWeights =
       (k5Cell 12).p.toNat := by decide
theorem k5_panel_012_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        99931442915419293263749900490427960 9 k5NegWeights =
       (k5Cell 12).n.toNat := by decide
#print axioms k5_panel_012_pos_exact
#print axioms k5_panel_012_neg_exact

theorem k5_panel_013_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        99928674180467949326253588081097857 1 k5PosWeights =
       (k5Cell 13).p.toNat := by decide
theorem k5_panel_013_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        99930072253242612715636587984160629 9 k5NegWeights =
       (k5Cell 13).n.toNat := by decide
#print axioms k5_panel_013_pos_exact
#print axioms k5_panel_013_neg_exact

theorem k5_panel_014_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        99927248183110254564030850339542082 1 k5PosWeights =
       (k5Cell 14).p.toNat := by decide
theorem k5_panel_014_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        99928674197190194679350390626495912 9 k5NegWeights =
       (k5Cell 14).n.toNat := by decide
#print axioms k5_panel_014_pos_exact
#print axioms k5_panel_014_neg_exact

theorem k5_panel_015_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        99925793686769148592580921789741008 1 k5PosWeights =
       (k5Cell 15).p.toNat := by decide
theorem k5_panel_015_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        99927248200166701422657553623538561 9 k5NegWeights =
       (k5Cell 15).n.toNat := by decide
#print axioms k5_panel_015_pos_exact
#print axioms k5_panel_015_neg_exact
end GPT6HardClose
