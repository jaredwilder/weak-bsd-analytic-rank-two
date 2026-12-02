import PanelLogBase
import RealNodePair_042
import RealNodePair_043
/-! Original 617-cell real log certificate: block 042, rows 336-343.
Each row value and both true endpoint inequalities are checked by Lean.
Python only generated the proof obligations; it is not trusted. -/
namespace GPT6RealPanelLog
open GPT6WitnessBridge FearlessGridWitness
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
private theorem row_l_336 : (witnessRow 336).l = 29456847971807906957068848229970666931 := by decide
private theorem row_u_336 : (witnessRow 336).u = 29720639080161508379785654763542853380 := by decide
theorem row_log_336 : RowLogBounds 336 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_336, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_336).1
  · simpa only [row_u_336, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_337).2.1

private theorem row_l_337 : (witnessRow 337).l = 29720639080161508379785631690007102935 := by decide
private theorem row_u_337 : (witnessRow 337).u = 29986000369061570271911156531010214168 := by decide
theorem row_log_337 : RowLogBounds 337 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_337, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_337).1
  · simpa only [row_u_337, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_338).2.1

private theorem row_l_338 : (witnessRow 338).l = 29986000369061570271911133320336359185 := by decide
private theorem row_u_338 : (witnessRow 338).u = 30252936497797548005758161983036371930 := by decide
theorem row_log_338 : RowLogBounds 338 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_338, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_338).1
  · simpa only [row_u_338, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_339).2.1

private theorem row_l_339 : (witnessRow 339).l = 30252936497797548005758138634818033143 := by decide
private theorem row_u_339 : (witnessRow 339).u = 30521452125658896953639456633480962919 := by decide
theorem row_log_339 : RowLogBounds 339 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_339, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_339).1
  · simpa only [row_u_339, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_340).2.1

private theorem row_l_340 : (witnessRow 340).l = 30521452125658896953639433147311507748 := by decide
private theorem row_u_340 : (witnessRow 340).u = 30791551911935072487867825996203626826 := by decide
theorem row_log_340 : RowLogBounds 340 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_340, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_340).1
  · simpa only [row_u_340, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_341).2.1

private theorem row_l_341 : (witnessRow 341).l = 30791551911935072487867802371674873415 := by decide
private theorem row_u_341 : (witnessRow 341).u = 31063240515915529980756055585064025596 := by decide
theorem row_log_341 : RowLogBounds 341 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_341, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_341).1
  · simpa only [row_u_341, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_342).2.1

private theorem row_l_342 : (witnessRow 342).l = 31063240515915529980756031821759008493 := by decide
private theorem row_u_342 : (witnessRow 342).u = 31336522596889724804616930913921943987 := by decide
theorem row_log_342 : RowLogBounds 342 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_342, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_342).1
  · simpa only [row_u_342, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_343).2.1

private theorem row_l_343 : (witnessRow 343).l = 31336522596889724804616907011377308896 := by decide
private theorem row_u_343 : (witnessRow 343).u = 31611402814147112331763237496637813152 := by decide
theorem row_log_343 : RowLogBounds 343 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_343, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_343).1
  · simpa only [row_u_343, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_344).2.1

theorem block_042_all_rows (i : ℕ)
    (hlo : 336 ≤ i) (hhi : i < 344) : RowLogBounds i := by
  interval_cases i <;> first
    | exact row_log_336
    | exact row_log_337
    | exact row_log_338
    | exact row_log_339
    | exact row_log_340
    | exact row_log_341
    | exact row_log_342
    | exact row_log_343

#print axioms block_042_all_rows
end GPT6RealPanelLog
