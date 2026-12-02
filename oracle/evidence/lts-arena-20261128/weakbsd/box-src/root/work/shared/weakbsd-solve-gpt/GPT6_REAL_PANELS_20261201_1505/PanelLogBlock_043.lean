import PanelLogBase
import RealNodePair_043
import RealNodePair_044
/-! Original 617-cell real log certificate: block 043, rows 344-351.
Each row value and both true endpoint inequalities are checked by Lean.
Python only generated the proof obligations; it is not trusted. -/
namespace GPT6RealPanelLog
open GPT6WitnessBridge FearlessGridWitness
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
private theorem row_l_344 : (witnessRow 344).l = 31611402814147112331763213454160839391 := by decide
private theorem row_u_344 : (witnessRow 344).u = 31887885826977147934507760847075240672 := by decide
theorem row_log_344 : RowLogBounds 344 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_344, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_344).1
  · simpa only [row_u_344, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_345).2.1

private theorem row_l_345 : (witnessRow 345).l = 31887885826977147934507736662906882946 := by decide
private theorem row_u_345 : (witnessRow 345).u = 32165976294669286985163286479112547155 := by decide
theorem row_log_345 : RowLogBounds 345 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_345, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_345).1
  · simpa only [row_u_345, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_346).2.1

private theorem row_l_346 : (witnessRow 346).l = 32165976294669286985163262146814255944 := by decide
private theorem row_u_346 : (witnessRow 346).u = 32445678876512984856042599906692455698 := by decide
theorem row_log_346 : RowLogBounds 346 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_346, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_346).1
  · simpa only [row_u_346, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_347).2.1

private theorem row_l_347 : (witnessRow 347).l = 32445678876512984856042575400372045613 := by decide
private theorem row_u_347 : (witnessRow 347).u = 32726998231797696919458486644025052237 := by decide
theorem row_log_347 : RowLogBounds 347 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_347, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_347).1
  · simpa only [row_u_347, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_348).2.1

private theorem row_l_348 : (witnessRow 348).l = 32726998231797696919458461860932013287 := by decide
private theorem row_u_348 : (witnessRow 348).u = 33009939019812878547723732206376301581 := by decide
theorem row_log_348 : RowLogBounds 348 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_348, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_348).1
  · simpa only [row_u_348, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_349).2.1

private theorem row_l_349 : (witnessRow 349).l = 33009939019812878547723706754330066626 := by decide
private theorem row_u_349 : (witnessRow 349).u = 33294505899847985113151122112990123095 := by decide
theorem row_log_349 : RowLogBounds 349 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_349, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_349).1
  · simpa only [row_u_349, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_350).2.1

private theorem row_l_350 : (witnessRow 350).l = 33294505899847985113151094558160023950 := by decide
private theorem row_u_350 : (witnessRow 350).u = 33580703531192471988053441861350015147 := by decide
theorem row_log_350 : RowLogBounds 350 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_350, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_350).1
  · simpa only [row_u_350, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_351).2.1

private theorem row_l_351 : (witnessRow 351).l = 33580703531192471988053414049743778128 := by decide
private theorem row_u_351 : (witnessRow 351).u = 33868536573135794544743476973944437089 := by decide
theorem row_log_351 : RowLogBounds 351 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_351, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_351).1
  · simpa only [row_u_351, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_352).2.1

theorem block_043_all_rows (i : ℕ)
    (hlo : 344 ≤ i) (hhi : i < 352) : RowLogBounds i := by
  interval_cases i <;> first
    | exact row_log_344
    | exact row_log_345
    | exact row_log_346
    | exact row_log_347
    | exact row_log_348
    | exact row_log_349
    | exact row_log_350
    | exact row_log_351

#print axioms block_043_all_rows
end GPT6RealPanelLog
