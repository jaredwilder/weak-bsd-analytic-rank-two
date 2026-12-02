import PanelLogBase
import RealNodePair_045
import RealNodePair_046
/-! Original 617-cell real log certificate: block 045, rows 360-367.
Each row value and both true endpoint inequalities are checked by Lean.
Python only generated the proof obligations; it is not trusted. -/
namespace GPT6RealPanelLog
open GPT6WitnessBridge FearlessGridWitness
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
private theorem row_l_360 : (witnessRow 360).l = 36230634804975104220155743412162574963 := by decide
private theorem row_u_360 : (witnessRow 360).u = 36533396210333439667010594187176638671 := by decide
theorem row_log_360 : RowLogBounds 360 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_360, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_360).1
  · simpa only [row_u_360, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_361).2.1

private theorem row_l_361 : (witnessRow 361).l = 36533396210333439667010564768289321085 := by decide
private theorem row_u_361 : (witnessRow 361).u = 36837839619185164518780986209393802633 := by decide
theorem row_log_361 : RowLogBounds 361 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_361, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_361).1
  · simpa only [row_u_361, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_362).2.1

private theorem row_l_362 : (witnessRow 362).l = 36837839619185164518780956627295217861 := by decide
private theorem row_u_362 : (witnessRow 362).u = 37143969690819734147779734248801236284 := by decide
theorem row_log_362 : RowLogBounds 362 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_362, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_362).1
  · simpa only [row_u_362, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_363).2.1

private theorem row_l_363 : (witnessRow 363).l = 37143969690819734147779704503039901026 := by decide
private theorem row_u_363 : (witnessRow 363).u = 37451791084526603926319623819258575333 := by decide
theorem row_log_363 : RowLogBounds 363 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_363, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_363).1
  · simpa only [row_u_363, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_364).2.1

private theorem row_l_364 : (witnessRow 364).l = 37451791084526603926319593909383006308 := by decide
private theorem row_u_364 : (witnessRow 364).u = 37761308459595229226713440434625455367 := by decide
theorem row_log_364 : RowLogBounds 364 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_364, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_364).1
  · simpa only [row_u_364, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_365).2.1

private theorem row_l_365 : (witnessRow 365).l = 37761308459595229226713410360184168960 := by decide
private theorem row_u_365 : (witnessRow 365).u = 38072526475315065421273969608761512114 := by decide
theorem row_log_365 : RowLogBounds 365 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_365, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_365).1
  · simpa only [row_u_365, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_366).2.1

private theorem row_l_366 : (witnessRow 366).l = 38072526475315065421273939369303024719 := by decide
private theorem row_u_366 : (witnessRow 366).u = 38385449790975567882313996855526380831 := by decide
theorem row_log_366 : RowLogBounds 366 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_366, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_366).1
  · simpa only [row_u_366, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_367).2.1

private theorem row_l_367 : (witnessRow 367).l = 38385449790975567882313966450599209315 := by decide
private theorem row_u_367 : (witnessRow 367).u = 38700083065866191982146307688779697243 := by decide
theorem row_log_367 : RowLogBounds 367 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_367, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_367).1
  · simpa only [row_u_367, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_368).2.1

theorem block_045_all_rows (i : ℕ)
    (hlo : 360 ≤ i) (hhi : i < 368) : RowLogBounds i := by
  interval_cases i <;> first
    | exact row_log_360
    | exact row_log_361
    | exact row_log_362
    | exact row_log_363
    | exact row_log_364
    | exact row_log_365
    | exact row_log_366
    | exact row_log_367

#print axioms block_045_all_rows
end GPT6RealPanelLog
