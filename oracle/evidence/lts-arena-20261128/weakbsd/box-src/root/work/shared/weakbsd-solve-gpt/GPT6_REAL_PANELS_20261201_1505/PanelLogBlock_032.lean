import PanelLogBase
import RealNodePair_032
import RealNodePair_033
/-! Original 617-cell real log certificate: block 032, rows 256-263.
Each row value and both true endpoint inequalities are checked by Lean.
Python only generated the proof obligations; it is not trusted. -/
namespace GPT6RealPanelLog
open GPT6WitnessBridge FearlessGridWitness
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
private theorem row_l_256 : (witnessRow 256).l = 13028317599883942003687938710958977244 := by decide
private theorem row_u_256 : (witnessRow 256).u = 13181590362356112167132343912847826266 := by decide
theorem row_log_256 : RowLogBounds 256 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_256, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_256).1
  · simpa only [row_u_256, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_257).2.1

private theorem row_l_257 : (witnessRow 257).l = 13181590362356112167132333475837199365 := by decide
private theorem row_u_257 : (witnessRow 257).u = 13336060562218313014962615820717778630 := by decide
theorem row_log_257 : RowLogBounds 257 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_257, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_257).1
  · simpa only [row_u_257, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_258).2.1

private theorem row_l_258 : (witnessRow 258).l = 13336060562218313014962605302327259939 := by decide
private theorem row_u_258 : (witnessRow 258).u = 13491732858759999919491550304375243594 := by decide
theorem row_log_258 : RowLogBounds 258 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_258, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_258).1
  · simpa only [row_u_258, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_259).2.1

private theorem row_l_259 : (witnessRow 259).l = 13491732858759999919491539704288794621 := by decide
private theorem row_u_259 : (witnessRow 259).u = 13648611911270628253031932877679856575 := by decide
theorem row_log_259 : RowLogBounds 259 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_259, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_259).1
  · simpa only [row_u_259, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_260).2.1

private theorem row_l_260 : (witnessRow 260).l = 13648611911270628253031922195581438983 := by decide
private theorem row_u_260 : (witnessRow 260).u = 13806702379039653387896549054491253219 := by decide
theorem row_log_260 : RowLogBounds 260 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_260, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_260).1
  · simpa only [row_u_260, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_261).2.1

private theorem row_l_261 : (witnessRow 261).l = 13806702379039653387896538290064828670 := by decide
private theorem row_u_261 : (witnessRow 261).u = 13966008921356530696398184348669069176 := by decide
theorem row_log_261 : RowLogBounds 261 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_261, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_261).1
  · simpa only [row_u_261, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_262).2.1

private theorem row_l_262 : (witnessRow 262).l = 13966008921356530696398173501598599100 := by decide
private theorem row_u_262 : (witnessRow 262).u = 14126536197510715550849624274072939868 := by decide
theorem row_log_262 : RowLogBounds 262 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_262, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_262).1
  · simpa only [row_u_262, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_263).2.1

private theorem row_l_263 : (witnessRow 263).l = 14126536197510715550849613344042385922 := by decide
private theorem row_u_263 : (witnessRow 263).u = 14288288866791663323563654344562500939 := by decide
theorem row_log_263 : RowLogBounds 263 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_263, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_263).1
  · simpa only [row_u_263, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_264).2.1

theorem block_032_all_rows (i : ℕ)
    (hlo : 256 ≤ i) (hhi : i < 264) : RowLogBounds i := by
  interval_cases i <;> first
    | exact row_log_256
    | exact row_log_257
    | exact row_log_258
    | exact row_log_259
    | exact row_log_260
    | exact row_log_261
    | exact row_log_262
    | exact row_log_263

#print axioms block_032_all_rows
end GPT6RealPanelLog
