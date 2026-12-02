import PanelLogBase
import RealNodePair_035
import RealNodePair_036
/-! Original 617-cell real log certificate: block 035, rows 280-287.
Each row value and both true endpoint inequalities are checked by Lean.
Python only generated the proof obligations; it is not trusted. -/
namespace GPT6RealPanelLog
open GPT6WitnessBridge FearlessGridWitness
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
private theorem row_l_280 : (witnessRow 280).l = 17046787020722168377933360413954798764 := by decide
private theorem row_u_280 : (witnessRow 280).u = 17230084244444757724967620679638855442 := by decide
theorem row_log_280 : RowLogBounds 280 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_280, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_280).1
  · simpa only [row_u_280, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_281).2.1

private theorem row_l_281 : (witnessRow 281).l = 17230084244444757724967606419804989837 := by decide
private theorem row_u_281 : (witnessRow 281).u = 17414690728504306691894596231730246737 := by decide
theorem row_log_281 : RowLogBounds 281 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_281, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_281).1
  · simpa only [row_u_281, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_282).2.1

private theorem row_l_282 : (witnessRow 282).l = 17414690728504306691894581870222308279 := by decide
private theorem row_u_282 : (witnessRow 282).u = 17600611132190270651027086692240623547 := by decide
theorem row_log_282 : RowLogBounds 282 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_282, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_282).1
  · simpa only [row_u_282, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_283).2.1

private theorem row_l_283 : (witnessRow 283).l = 17600611132190270651027072228697425569 := by decide
private theorem row_u_283 : (witnessRow 283).u = 17787850114792104974677877575029621445 := by decide
theorem row_log_283 : RowLogBounds 283 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_283, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_283).1
  · simpa only [row_u_283, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_284).2.1

private theorem row_l_284 : (witnessRow 284).l = 17787850114792104974677863009089977100 := by decide
private theorem row_u_284 : (witnessRow 284).u = 17976412335599265035159754393956876102 := by decide
theorem row_log_284 : RowLogBounds 284 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_284, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_284).1
  · simpa only [row_u_284, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_285).2.1

private theorem row_l_285 : (witnessRow 285).l = 17976412335599265035159739725259598532 := by decide
private theorem row_u_285 : (witnessRow 285).u = 18166302453901206204785502662882022897 := by decide
theorem row_log_285 : RowLogBounds 285 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_285, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_285).1
  · simpa only [row_u_285, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_286).2.1

private theorem row_l_286 : (witnessRow 286).l = 18166302453901206204785487891065925442 := by decide
private theorem row_u_286 : (witnessRow 286).u = 18357525128987383855867907895664697498 := by decide
theorem row_log_286 : RowLogBounds 286 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_286, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_286).1
  · simpa only [row_u_286, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_287).2.1

private theorem row_l_287 : (witnessRow 287).l = 18357525128987383855867893020368593492 := by decide
private theorem row_u_287 : (witnessRow 287).u = 18550085020147253360719755606164535584 := by decide
theorem row_log_287 : RowLogBounds 287 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_287, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_287).1
  · simpa only [row_u_287, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_288).2.1

theorem block_035_all_rows (i : ℕ)
    (hlo : 280 ≤ i) (hhi : i < 288) : RowLogBounds i := by
  interval_cases i <;> first
    | exact row_log_280
    | exact row_log_281
    | exact row_log_282
    | exact row_log_283
    | exact row_log_284
    | exact row_log_285
    | exact row_log_286
    | exact row_log_287

#print axioms block_035_all_rows
end GPT6RealPanelLog
