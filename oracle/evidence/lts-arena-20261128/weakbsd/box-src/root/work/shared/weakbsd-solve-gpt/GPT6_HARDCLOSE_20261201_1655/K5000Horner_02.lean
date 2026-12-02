import K5000HornerData
/-! EXACT outward-rounded positive/negative fixedpoint sparse Horner
arithmetics for eight original REAL E2605 K5000 variable-error panels.
Only kernel decide, no native_decide, no numerical oracle. -/
namespace GPT6HardClose
set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000

theorem k5_panel_016_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        99924310122311580884276510136627336 1 k5PosWeights =
       (k5Cell 16).p.toNat := by decide
theorem k5_panel_016_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        99925793704166471157076067091632756 9 k5NegWeights =
       (k5Cell 16).n.toNat := by decide
#print axioms k5_panel_016_pos_exact
#print axioms k5_panel_016_neg_exact

theorem k5_panel_017_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        99922796909256023826805997531257413 1 k5PosWeights =
       (k5Cell 17).p.toNat := by decide
theorem k5_panel_017_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        99924310140056586442085961337879493 9 k5NegWeights =
       (k5Cell 17).n.toNat := by decide
#print axioms k5_panel_017_pos_exact
#print axioms k5_panel_017_neg_exact

theorem k5_panel_018_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        99921253455546883023278470301056574 1 k5PosWeights =
       (k5Cell 18).p.toNat := by decide
theorem k5_panel_018_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        99922796927355655398204015582632228 9 k5NegWeights =
       (k5Cell 18).n.toNat := by decide
#print axioms k5_panel_018_pos_exact
#print axioms k5_panel_018_neg_exact

theorem k5_panel_019_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        99919679157324451471208708272212753 1 k5PosWeights =
       (k5Cell 19).p.toNat := by decide
theorem k5_panel_019_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        99921253474008222059356793939518207 9 k5NegWeights =
       (k5Cell 19).n.toNat := by decide
#print axioms k5_panel_019_pos_exact
#print axioms k5_panel_019_neg_exact

theorem k5_panel_020_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        99918073398690320742695064037603559 1 k5PosWeights =
       (k5Cell 20).p.toNat := by decide
theorem k5_panel_020_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        99919679176154720605152937079454218 9 k5NegWeights =
       (k5Cell 20).n.toNat := by decide
#print axioms k5_panel_020_pos_exact
#print axioms k5_panel_020_neg_exact

theorem k5_panel_021_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        99916435551468160640964646633022106 1 k5PosWeights =
       (k5Cell 21).p.toNat := by decide
theorem k5_panel_021_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        99918073417896886595386975994671112 9 k5NegWeights =
       (k5Cell 21).n.toNat := by decide
#print axioms k5_panel_021_pos_exact
#print axioms k5_panel_021_neg_exact

theorem k5_panel_022_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        99914764974959777132015078224952654 1 k5PosWeights =
       (k5Cell 22).p.toNat := by decide
theorem k5_panel_022_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        99916435571058536681968762886310009 9 k5NegWeights =
       (k5Cell 22).n.toNat := by decide
#print axioms k5_panel_022_pos_exact
#print axioms k5_panel_022_neg_exact

theorem k5_panel_023_pos_exact :
    GPT6FixedPoint.sparseNodeLower k5CoefficientScale
        99913061015696356643890067425889513 1 k5PosWeights =
       (k5Cell 23).p.toNat := by decide
theorem k5_panel_023_neg_exact :
    GPT6FixedPoint.sparseNodeUpper k5CoefficientScale
        99914764994941626597027818033645221 9 k5NegWeights =
       (k5Cell 23).n.toNat := by decide
#print axioms k5_panel_023_pos_exact
#print axioms k5_panel_023_neg_exact
end GPT6HardClose
