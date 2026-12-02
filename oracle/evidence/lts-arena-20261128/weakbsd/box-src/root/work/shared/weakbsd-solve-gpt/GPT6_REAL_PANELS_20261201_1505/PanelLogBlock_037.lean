import PanelLogBase
import RealNodePair_037
import RealNodePair_038
/-! Original 617-cell real log certificate: block 037, rows 296-303.
Each row value and both true endpoint inequalities are checked by Lean.
Python only generated the proof obligations; it is not trusted. -/
namespace GPT6RealPanelLog
open GPT6WitnessBridge FearlessGridWitness
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
private theorem row_l_296 : (witnessRow 296).l = 20139263042813760812768712328267822020 := by decide
private theorem row_u_296 : (witnessRow 296).u = 20344067546662348755620906284775299218 := by decide
theorem row_log_296 : RowLogBounds 296 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_296, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_296).1
  · simpa only [row_u_296, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_297).2.1

private theorem row_l_297 : (witnessRow 297).l = 20344067546662348755620890354813856947 := by decide
private theorem row_u_297 : (witnessRow 297).u = 20550255859479182275370382034726727602 := by decide
theorem row_log_297 : RowLogBounds 297 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_297, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_297).1
  · simpa only [row_u_297, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_298).2.1

private theorem row_l_298 : (witnessRow 298).l = 20550255859479182275370365997312224218 := by decide
private theorem row_u_298 : (witnessRow 298).u = 20757832640553716744329940914851310557 := by decide
theorem row_log_298 : RowLogBounds 298 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_298, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_298).1
  · simpa only [row_u_298, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_299).2.1

private theorem row_l_299 : (witnessRow 299).l = 20757832640553716744329924769622559411 := by decide
private theorem row_u_299 : (witnessRow 299).u = 20966802549175407534812368439008683761 := by decide
theorem row_log_299 : RowLogBounds 299 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_299, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_299).1
  · simpa only [row_u_299, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_300).2.1

private theorem row_l_300 : (witnessRow 300).l = 20966802549175407534812352185604498200 := by decide
private theorem row_u_300 : (witnessRow 300).u = 21177170244633710019130450121058482899 := by decide
theorem row_log_300 : RowLogBounds 300 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_300, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_300).1
  · simpa only [row_u_300, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_301).2.1

private theorem row_l_301 : (witnessRow 301).l = 21177170244633710019130433759117675838 := by decide
private theorem row_u_301 : (witnessRow 301).u = 21388940386218079569596971474860343325 := by decide
theorem row_log_301 : RowLogBounds 301 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_301, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_301).1
  · simpa only [row_u_301, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_302).2.1

private theorem row_l_302 : (witnessRow 302).l = 21388940386218079569596955004021727577 := by decide
private theorem row_u_302 : (witnessRow 302).u = 21602117633217971558524718014273900723 := by decide
theorem row_log_302 : RowLogBounds 302 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_302, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_302).1
  · simpa only [row_u_302, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_303).2.1

private theorem row_l_303 : (witnessRow 303).l = 21602117633217971558524701434176284765 := by decide
private theorem row_u_303 : (witnessRow 303).u = 21816706644922841358226475253158790877 := by decide
theorem row_log_303 : RowLogBounds 303 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_303, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_303).1
  · simpa only [row_u_303, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_304).2.1

theorem block_037_all_rows (i : ℕ)
    (hlo : 296 ≤ i) (hhi : i < 304) : RowLogBounds i := by
  interval_cases i <;> first
    | exact row_log_296
    | exact row_log_297
    | exact row_log_298
    | exact row_log_299
    | exact row_log_300
    | exact row_log_301
    | exact row_log_302
    | exact row_log_303

#print axioms block_037_all_rows
end GPT6RealPanelLog
