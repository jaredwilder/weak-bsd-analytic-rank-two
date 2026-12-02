import PanelLogBase
import RealNodePair_044
import RealNodePair_045
/-! Original 617-cell real log certificate: block 044, rows 352-359.
Each row value and both true endpoint inequalities are checked by Lean.
Python only generated the proof obligations; it is not trusted. -/
namespace GPT6RealPanelLog
open GPT6WitnessBridge FearlessGridWitness
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
private theorem row_l_352 : (witnessRow 352).l = 33868536573135794544743449003641767539 := by decide
private theorem row_u_352 : (witnessRow 352).u = 34158009684967408155534012965132773284 := by decide
theorem row_log_352 : RowLogBounds 352 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_352, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_352).1
  · simpa only [row_u_352, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_353).2.1

private theorem row_l_353 : (witnessRow 353).l = 34158009684967408155533984835682187607 := by decide
private theorem row_u_353 : (witnessRow 353).u = 34449127525976768192737835348774659021 := by decide
theorem row_log_353 : RowLogBounds 353 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_353, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_353).1
  · simpa only [row_u_353, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_354).2.1

private theorem row_l_354 : (witnessRow 354).l = 34449127525976768192737807059724674052 := by decide
private theorem row_u_354 : (witnessRow 354).u = 34741894755453330028667729638729730009 := by decide
theorem row_log_354 : RowLogBounds 354 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_354, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_354).1
  · simpa only [row_u_354, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_355).2.1

private theorem row_l_355 : (witnessRow 355).l = 34741894755453330028667701189628862161 := by decide
private theorem row_u_355 : (witnessRow 355).u = 35036316032686549035636481348857621978 := by decide
theorem row_log_355 : RowLogBounds 355 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_355, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_355).1
  · simpa only [row_u_355, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_356).2.1

private theorem row_l_356 : (witnessRow 356).l = 35036316032686549035636452739254387644 := by decide
private theorem row_u_356 : (witnessRow 356).u = 35332396016965880585956875993017970197 := by decide
theorem row_log_356 : RowLogBounds 356 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_356, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_356).1
  · simpa only [row_u_356, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_357).2.1

private theorem row_l_357 : (witnessRow 357).l = 35332396016965880585956847222460886076 := by decide
private theorem row_u_357 : (witnessRow 357).u = 35630139367580780051941699085070410386 := by decide
theorem row_log_357 : RowLogBounds 357 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_357, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_357).1
  · simpa only [row_u_357, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_358).2.1

private theorem row_l_358 : (witnessRow 358).l = 35630139367580780051941670153107993185 := by decide
private theorem row_u_358 : (witnessRow 358).u = 35929550743820702805903736138874578275 := by decide
theorem row_log_358 : RowLogBounds 358 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_358, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_358).1
  · simpa only [row_u_358, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_359).2.1

private theorem row_l_359 : (witnessRow 359).l = 35929550743820702805903707045055344244 := by decide
private theorem row_u_359 : (witnessRow 359).u = 36230634804975104220155772668290109129 := by decide
theorem row_log_359 : RowLogBounds 359 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_359, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_359).1
  · simpa only [row_u_359, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_360).2.1

theorem block_044_all_rows (i : ℕ)
    (hlo : 352 ≤ i) (hhi : i < 360) : RowLogBounds i := by
  interval_cases i <;> first
    | exact row_log_352
    | exact row_log_353
    | exact row_log_354
    | exact row_log_355
    | exact row_log_356
    | exact row_log_357
    | exact row_log_358
    | exact row_log_359

#print axioms block_044_all_rows
end GPT6RealPanelLog
