import PanelLogBase
import RealNodePair_031
import RealNodePair_032
/-! Original 617-cell real log certificate: block 031, rows 248-255.
Each row value and both true endpoint inequalities are checked by Lean.
Python only generated the proof obligations; it is not trusted. -/
namespace GPT6RealPanelLog
open GPT6WitnessBridge FearlessGridWitness
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
private theorem row_l_248 : (witnessRow 248).l = 11844684131413040656490093146803119165 := by decide
private theorem row_u_248 : (witnessRow 248).u = 11988545129185358748107759715082389153 := by decide
theorem row_log_248 : RowLogBounds 248 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_248, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_248).1
  · simpa only [row_u_248, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_249).2.1

private theorem row_l_249 : (witnessRow 249).l = 11988545129185358748107749917733513569 := by decide
private theorem row_u_249 : (witnessRow 249).u = 12133566290032064545609009515599121978 := by decide
theorem row_log_249 : RowLogBounds 249 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_249, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_249).1
  · simpa only [row_u_249, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_250).2.1

private theorem row_l_250 : (witnessRow 250).l = 12133566290032064545608999639398661927 := by decide
private theorem row_u_250 : (witnessRow 250).u = 12279752273242613421306637781026282745 := by decide
theorem row_log_250 : RowLogBounds 250 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_250, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_250).1
  · simpa only [row_u_250, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_251).2.1

private theorem row_l_251 : (witnessRow 251).l = 12279752273242613421306627825658199880 := by decide
private theorem row_u_251 : (witnessRow 251).u = 12427107738106460747513430025223507095 := by decide
theorem row_log_251 : RowLogBounds 251 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_251, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_251).1
  · simpa only [row_u_251, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_252).2.1

private theorem row_l_252 : (witnessRow 252).l = 12427107738106460747513419990371762854 := by decide
private theorem row_u_252 : (witnessRow 252).u = 12575637343913061896542171762050430458 := by decide
theorem row_log_252 : RowLogBounds 252 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_252, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_252).1
  · simpa only [row_u_252, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_253).2.1

private theorem row_l_253 : (witnessRow 253).l = 12575637343913061896542161647398986495 := by decide
private theorem row_u_253 : (witnessRow 253).u = 12725345749951872240705648505366688474 := by decide
theorem row_log_253 : RowLogBounds 253 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_253, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_253).1
  · simpa only [row_u_253, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_254).2.1

private theorem row_l_254 : (witnessRow 254).l = 12725345749951872240705638310599506455 := by decide
private theorem row_u_254 : (witnessRow 254).u = 12876237615512347152316645769031916793 := by decide
theorem row_log_254 : RowLogBounds 254 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_254, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_254).1
  · simpa only [row_u_254, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_255).2.1

private theorem row_l_255 : (witnessRow 255).l = 12876237615512347152316635493832958157 := by decide
private theorem row_u_255 : (witnessRow 255).u = 13028317599883942003687949066905750841 := by decide
theorem row_log_255 : RowLogBounds 255 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_255, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_255).1
  · simpa only [row_u_255, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_256).2.1

theorem block_031_all_rows (i : ℕ)
    (hlo : 248 ≤ i) (hhi : i < 256) : RowLogBounds i := by
  interval_cases i <;> first
    | exact row_log_248
    | exact row_log_249
    | exact row_log_250
    | exact row_log_251
    | exact row_log_252
    | exact row_log_253
    | exact row_log_254
    | exact row_log_255

#print axioms block_031_all_rows
end GPT6RealPanelLog
