import PanelLogBase
import RealNodePair_033
import RealNodePair_034
/-! Original 617-cell real log certificate: block 033, rows 264-271.
Each row value and both true endpoint inequalities are checked by Lean.
Python only generated the proof obligations; it is not trusted. -/
namespace GPT6RealPanelLog
open GPT6WitnessBridge FearlessGridWitness
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
private theorem row_l_264 : (witnessRow 264).l = 14288288866791663323563643331255824800 := by decide
private theorem row_u_264 : (witnessRow 264).u = 14451271588488829386853060073997388043 := by decide
theorem row_log_264 : RowLogBounds 264 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_264, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_264).1
  · simpa only [row_u_264, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_265).2.1

private theorem row_l_265 : (witnessRow 265).l = 14451271588488829386853048977098551131 := by decide
private theorem row_u_265 : (witnessRow 265).u = 14615489021891669113030626976237236598 := by decide
theorem row_log_265 : RowLogBounds 265 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_265, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_265).1
  · simpa only [row_u_265, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_266).2.1

private theorem row_l_266 : (witnessRow 266).l = 14615489021891669113030615795430200578 := by decide
private theorem row_u_266 : (witnessRow 266).u = 14780945826289637874409140565141682251 := by decide
theorem row_log_266 : RowLogBounds 266 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_266, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_266).1
  · simpa only [row_u_266, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_267).2.1

private theorem row_l_267 : (witnessRow 267).l = 14780945826289637874409129300110408202 := by decide
private theorem row_u_267 : (witnessRow 267).u = 14947646660972191043301386354570360661 := by decide
theorem row_log_267 : RowLogBounds 267 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_267, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_267).1
  · simpa only [row_u_267, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_268).2.1

private theorem row_l_268 : (witnessRow 268).l = 14947646660972191043301375004998806277 := by decide
private theorem row_u_268 : (witnessRow 268).u = 15115596185228783992020149858382907320 := by decide
theorem row_log_268 : RowLogBounds 268 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_268, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_268).1
  · simpa only [row_u_268, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_269).2.1

private theorem row_l_269 : (witnessRow 269).l = 15115596185228783992020138423955006110 := by decide
private theorem row_u_269 : (witnessRow 269).u = 15284799058348872092878216590438958308 := by decide
theorem row_log_269 : RowLogBounds 269 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_269, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_269).1
  · simpa only [row_u_269, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_270).2.1

private theorem row_l_270 : (witnessRow 270).l = 15284799058348872092878205070838482277 := by decide
private theorem row_u_270 : (witnessRow 270).u = 15455259939621910718188372064598151810 := by decide
theorem row_log_270 : RowLogBounds 270 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_270, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_270).1
  · simpa only [row_u_270, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_271).2.1

private theorem row_l_271 : (witnessRow 271).l = 15455259939621910718188360459507883962 := by decide
private theorem row_u_271 : (witnessRow 271).u = 15626983488337355240263401794720140258 := by decide
theorem row_log_271 : RowLogBounds 271 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_271, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_271).1
  · simpa only [row_u_271, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_272).2.1

theorem block_033_all_rows (i : ℕ)
    (hlo : 264 ≤ i) (hhi : i < 272) : RowLogBounds i := by
  interval_cases i <;> first
    | exact row_log_264
    | exact row_log_265
    | exact row_log_266
    | exact row_log_267
    | exact row_log_268
    | exact row_log_269
    | exact row_log_270
    | exact row_log_271

#print axioms block_033_all_rows
end GPT6RealPanelLog
