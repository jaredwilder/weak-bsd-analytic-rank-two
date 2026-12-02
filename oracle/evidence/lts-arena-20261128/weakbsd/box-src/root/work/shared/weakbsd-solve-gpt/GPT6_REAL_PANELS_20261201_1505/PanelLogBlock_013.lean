import PanelLogBase
import RealNodePair_013
import RealNodePair_014
/-! Original 617-cell real log certificate: block 013, rows 104-111.
Each row value and both true endpoint inequalities are checked by Lean.
Python only generated the proof obligations; it is not trusted. -/
namespace GPT6RealPanelLog
open GPT6WitnessBridge FearlessGridWitness
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
private theorem row_l_104 : (witnessRow 104).l = 873511162321320208194043150828549982 := by decide
private theorem row_u_104 : (witnessRow 104).u = 898951659295895598055080297050557976 := by decide
theorem row_log_104 : RowLogBounds 104 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_104, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_104).1
  · simpa only [row_u_104, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_105).2.1

private theorem row_l_105 : (witnessRow 105).l = 898951659295895598055079553103152748 := by decide
private theorem row_u_105 : (witnessRow 105).u = 924881381663285080758595844982188238 := by decide
theorem row_log_105 : RowLogBounds 105 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_105, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_105).1
  · simpa only [row_u_105, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_106).2.1

private theorem row_l_106 : (witnessRow 106).l = 924881381663285080758595084051982268 := by decide
private theorem row_u_106 : (witnessRow 106).u = 951304988712944028617375862022178510 := by decide
theorem row_log_106 : RowLogBounds 106 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_106, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_106).1
  · simpa only [row_u_106, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_107).2.1

private theorem row_l_107 : (witnessRow 107).l = 951304988712944028617375086667076340 := by decide
private theorem row_u_107 : (witnessRow 107).u = 978227139734327813944205862043832832 := by decide
theorem row_log_107 : RowLogBounds 107 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_107, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_107).1
  · simpa only [row_u_107, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_108).2.1

private theorem row_l_108 : (witnessRow 108).l = 978227139734327813944205072128389396 := by decide
private theorem row_u_108 : (witnessRow 108).u = 1005652494016891809051871358906786746 := by decide
theorem row_log_108 : RowLogBounds 108 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_108, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_108).1
  · simpa only [row_u_108, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_109).2.1

private theorem row_l_109 : (witnessRow 109).l = 1005652494016891809051870554295557026 := by decide
private theorem row_u_109 : (witnessRow 109).u = 1033585710850091386253157866470675841 := by decide
theorem row_log_109 : RowLogBounds 109 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_109, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_109).1
  · simpa only [row_u_109, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_110).2.1

private theorem row_l_110 : (witnessRow 110).l = 1033585710850091386253157047028214802 := by decide
private theorem row_u_110 : (witnessRow 110).u = 1062031449523381917860850898595135687 := by decide
theorem row_log_110 : RowLogBounds 110 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_110, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_110).1
  · simpa only [row_u_110, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_111).2.1

private theorem row_l_111 : (witnessRow 111).l = 1062031449523381917860850064185998308 := by decide
private theorem row_u_111 : (witnessRow 111).u = 1090994369326218776187735969139801873 := by decide
theorem row_log_111 : RowLogBounds 111 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_111, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_111).1
  · simpa only [row_u_111, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_112).2.1

theorem block_013_all_rows (i : ℕ)
    (hlo : 104 ≤ i) (hhi : i < 112) : RowLogBounds i := by
  interval_cases i <;> first
    | exact row_log_104
    | exact row_log_105
    | exact row_log_106
    | exact row_log_107
    | exact row_log_108
    | exact row_log_109
    | exact row_log_110
    | exact row_log_111

#print axioms block_013_all_rows
end GPT6RealPanelLog
