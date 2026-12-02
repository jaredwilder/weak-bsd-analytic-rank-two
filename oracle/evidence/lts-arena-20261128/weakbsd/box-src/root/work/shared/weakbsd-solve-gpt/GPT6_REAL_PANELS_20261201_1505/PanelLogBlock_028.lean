import PanelLogBase
import RealNodePair_028
import RealNodePair_029
/-! Original 617-cell real log certificate: block 028, rows 224-231.
Each row value and both true endpoint inequalities are checked by Lean.
Python only generated the proof obligations; it is not trusted. -/
namespace GPT6RealPanelLog
open GPT6WitnessBridge FearlessGridWitness
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
private theorem row_l_224 : (witnessRow 224).l = 8727954954609750209501880957028345441 := by decide
private theorem row_u_224 : (witnessRow 224).u = 8845369825433375053748967935206788224 := by decide
theorem row_log_224 : RowLogBounds 224 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_224, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_224).1
  · simpa only [row_u_224, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_225).2.1

private theorem row_l_225 : (witnessRow 225).l = 8845369825433375053748961078301897437 := by decide
private theorem row_u_225 : (witnessRow 225).u = 8963833036384458668372788735714480254 := by decide
theorem row_log_225 : RowLogBounds 225 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_225, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_225).1
  · simpa only [row_u_225, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_226).2.1

private theorem row_l_226 : (witnessRow 226).l = 8963833036384458668372781817723878674 := by decide
private theorem row_u_226 : (witnessRow 226).u = 9083349246752456425686135668501127162 := by decide
theorem row_log_226 : RowLogBounds 226 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_226, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_226).1
  · simpa only [row_u_226, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_227).2.1

private theorem row_l_227 : (witnessRow 227).l = 9083349246752456425686128689153924784 := by decide
private theorem row_u_227 : (witnessRow 227).u = 9203923115826823698001794247426364581 := by decide
theorem row_log_227 : RowLogBounds 227 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_227, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_227).1
  · simpa only [row_u_227, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_228).2.1

private theorem row_l_228 : (witnessRow 228).l = 9203923115826823698001787206451671393 := by decide
private theorem row_u_228 : (witnessRow 228).u = 9325559302897015857632549986349828151 := by decide
theorem row_log_228 : RowLogBounds 228 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_228, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_228).1
  · simpa only [row_u_228, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_229).2.1

private theorem row_l_229 : (witnessRow 229).l = 9325559302897015857632542883476753959 := by decide
private theorem row_u_229 : (witnessRow 229).u = 9448262467252488276891188399131153315 := by decide
theorem row_log_229 : RowLogBounds 229 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_229, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_229).1
  · simpa only [row_u_229, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_230).2.1

private theorem row_l_230 : (witnessRow 230).l = 9448262467252488276891181234088808116 := by decide
private theorem row_u_230 : (witnessRow 230).u = 9572037268182696328090494999629975713 := by decide
theorem row_log_230 : RowLogBounds 230 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_230, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_230).1
  · simpa only [row_u_230, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_231).2.1

private theorem row_l_231 : (witnessRow 231).l = 9572037268182696328090487772147469432 := by decide
private theorem row_u_231 : (witnessRow 231).u = 9696888364977095383543255301705930976 := by decide
theorem row_log_231 : RowLogBounds 231 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_231, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_231).1
  · simpa only [row_u_231, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_232).2.1

theorem block_028_all_rows (i : ℕ)
    (hlo : 224 ≤ i) (hhi : i < 232) : RowLogBounds i := by
  interval_cases i <;> first
    | exact row_log_224
    | exact row_log_225
    | exact row_log_226
    | exact row_log_227
    | exact row_log_228
    | exact row_log_229
    | exact row_log_230
    | exact row_log_231

#print axioms block_028_all_rows
end GPT6RealPanelLog
