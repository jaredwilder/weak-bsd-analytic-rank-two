import PanelLogBase
import RealNodePair_011
import RealNodePair_012
/-! Original 617-cell real log certificate: block 011, rows 88-95.
Each row value and both true endpoint inequalities are checked by Lean.
Python only generated the proof obligations; it is not trusted. -/
namespace GPT6RealPanelLog
open GPT6WitnessBridge FearlessGridWitness
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
private theorem row_l_088 : (witnessRow 88).l = 529195883955246789761616477664619696 := by decide
private theorem row_u_088 : (witnessRow 88).u = 547442438010727328681820020641719528 := by decide
theorem row_log_088 : RowLogBounds 88 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_088, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_088).1
  · simpa only [row_u_088, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_089).2.1

private theorem row_l_089 : (witnessRow 89).l = 547442438010727328681819663021679089 := by decide
private theorem row_u_089 : (witnessRow 89).u = 566103668827736003439933947498040450 := by decide
theorem row_log_089 : RowLogBounds 89 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_089, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_089).1
  · simpa only [row_u_089, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_090).2.1

private theorem row_l_090 : (witnessRow 90).l = 566103668827736003439933581796446263 := by decide
private theorem row_u_090 : (witnessRow 90).u = 585184235695728186348744121722001429 := by decide
theorem row_log_090 : RowLogBounds 90 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_090, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_090).1
  · simpa only [row_u_090, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_091).2.1

private theorem row_l_091 : (witnessRow 91).l = 585184235695728186348743747848556793 := by decide
private theorem row_u_091 : (witnessRow 91).u = 604688797904159249721036057173238014 := by decide
theorem row_log_091 : RowLogBounds 91 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_091, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_091).1
  · simpa only [row_u_091, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_092).2.1

private theorem row_l_092 : (witnessRow 92).l = 604688797904159249721035675037646192 := by decide
private theorem row_u_092 : (witnessRow 92).u = 624622014742484565869595267711385790 := by decide
theorem row_log_092 : RowLogBounds 92 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_092, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_092).1
  · simpa only [row_u_092, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_093).2.1

private theorem row_l_093 : (witnessRow 93).l = 624622014742484565869594877223349608 := by decide
private theorem row_u_093 : (witnessRow 93).u = 644988545500159507107207267196080338 := by decide
theorem row_log_093 : RowLogBounds 93 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_093, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_093).1
  · simpa only [row_u_093, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_094).2.1

private theorem row_l_094 : (witnessRow 94).l = 644988545500159507107206868265299572 := by decide
private theorem row_u_094 : (witnessRow 94).u = 665793049466639445746657569486957286 := by decide
theorem row_log_094 : RowLogBounds 94 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_094, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_094).1
  · simpa only [row_u_094, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_095).2.1

private theorem row_l_095 : (witnessRow 95).l = 665793049466639445746657162023111044 := by decide
private theorem row_u_095 : (witnessRow 95).u = 687040185931379754100731688443652557 := by decide
theorem row_log_095 : RowLogBounds 95 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_095, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_095).1
  · simpa only [row_u_095, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_096).2.1

theorem block_011_all_rows (i : ℕ)
    (hlo : 88 ≤ i) (hhi : i < 96) : RowLogBounds i := by
  interval_cases i <;> first
    | exact row_log_088
    | exact row_log_089
    | exact row_log_090
    | exact row_log_091
    | exact row_log_092
    | exact row_log_093
    | exact row_log_094
    | exact row_log_095

#print axioms block_011_all_rows
end GPT6RealPanelLog
