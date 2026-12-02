import PanelLogBase
import RealNodePair_050
import RealNodePair_051
/-! Original 617-cell real log certificate: block 050, rows 400-407.
Each row value and both true endpoint inequalities are checked by Lean.
Python only generated the proof obligations; it is not trusted. -/
namespace GPT6RealPanelLog
open GPT6WitnessBridge FearlessGridWitness
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
private theorem row_l_400 : (witnessRow 400).l = 49699087523971336378814463241842352408 := by decide
private theorem row_u_400 : (witnessRow 400).u = 50072763314840438426264845435101375842 := by decide
theorem row_log_400 : RowLogBounds 400 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_400, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_400).1
  · simpa only [row_u_400, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_401).2.1

private theorem row_l_401 : (witnessRow 401).l = 50072763314840438426264805505656777233 := by decide
private theorem row_u_401 : (witnessRow 401).u = 50448307480781144771142178955533110809 := by decide
theorem row_log_401 : RowLogBounds 401 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_401, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_401).1
  · simpa only [row_u_401, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_402).2.1

private theorem row_l_402 : (witnessRow 402).l = 50448307480781144771142138826690846682 := by decide
private theorem row_u_402 : (witnessRow 402).u = 50825724681082910785759289047540757769 := by decide
theorem row_log_402 : RowLogBounds 402 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_402, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_402).1
  · simpa only [row_u_402, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_403).2.1

private theorem row_l_403 : (witnessRow 403).l = 50825724681082910785759248718804196521 := by decide
private theorem row_u_403 : (witnessRow 403).u = 51205019575035191842428961224983952301 := by decide
theorem row_log_403 : RowLogBounds 403 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_403, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_403).1
  · simpa only [row_u_403, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_404).2.1

private theorem row_l_404 : (witnessRow 404).l = 51205019575035191842428920695856461947 := by decide
private theorem row_u_404 : (witnessRow 404).u = 51586196821927443313463981001722330164 := by decide
theorem row_log_404 : RowLogBounds 404 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_404, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_404).1
  · simpa only [row_u_404, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_405).2.1

private theorem row_l_405 : (witnessRow 405).l = 51586196821927443313463940271707278725 := by decide
private theorem row_u_405 : (witnessRow 405).u = 51969261081049120571177133891615526552 := by decide
theorem row_log_405 : RowLogBounds 405 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_405, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_405).1
  · simpa only [row_u_405, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_406).2.1

private theorem row_l_406 : (witnessRow 406).l = 51969261081049120571177092960216282409 := by decide
private theorem row_u_406 : (witnessRow 406).u = 52354217011689678987881205408523177223 := by decide
theorem row_log_406 : RowLogBounds 406 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_406, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_406).1
  · simpa only [row_u_406, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_407).2.1

private theorem row_l_407 : (witnessRow 407).l = 52354217011689678987881164275243107426 := by decide
private theorem row_u_407 : (witnessRow 407).u = 52741069273138573935888981066304917944 := by decide
theorem row_log_407 : RowLogBounds 407 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_407, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_407).1
  · simpa only [row_u_407, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_408).2.1

theorem block_050_all_rows (i : ℕ)
    (hlo : 400 ≤ i) (hhi : i < 408) : RowLogBounds i := by
  interval_cases i <;> first
    | exact row_log_400
    | exact row_log_401
    | exact row_log_402
    | exact row_log_403
    | exact row_log_404
    | exact row_log_405
    | exact row_log_406
    | exact row_log_407

#print axioms block_050_all_rows
end GPT6RealPanelLog
