import PanelLogBase
import RealNodePair_036
import RealNodePair_037
/-! Original 617-cell real log certificate: block 036, rows 288-295.
Each row value and both true endpoint inequalities are checked by Lean.
Python only generated the proof obligations; it is not trusted. -/
namespace GPT6RealPanelLog
open GPT6WitnessBridge FearlessGridWitness
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
private theorem row_l_288 : (witnessRow 288).l = 18550085020147253360719740627027238071 := by decide
private theorem row_u_288 : (witnessRow 288).u = 18743986786670270091653831308241172519 := by decide
theorem row_log_288 : RowLogBounds 288 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_288, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_288).1
  · simpa only [row_u_288, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_289).2.1

private theorem row_l_289 : (witnessRow 289).l = 18743986786670270091653816224901494835 := by decide
private theorem row_u_289 : (witnessRow 289).u = 18939235087845889420982920515754243983 := by decide
theorem row_log_289 : RowLogBounds 289 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_289, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_289).1
  · simpa only [row_u_289, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_290).2.1

private theorem row_l_290 : (witnessRow 290).l = 18939235087845889420982905327850999470 := by decide
private theorem row_u_290 : (witnessRow 290).u = 19135834582963566721019808742563385638 := by decide
theorem row_log_290 : RowLogBounds 290 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_290, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_290).1
  · simpa only [row_u_290, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_291).2.1

private theorem row_l_291 : (witnessRow 291).l = 19135834582963566721019793449735387346 := by decide
private theorem row_u_291 : (witnessRow 291).u = 19333789931312757364077281502528232872 := by decide
theorem row_log_291 : RowLogBounds 291 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_291, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_291).1
  · simpa only [row_u_291, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_292).2.1

private theorem row_l_292 : (witnessRow 292).l = 19333789931312757364077266104414294123 := by decide
private theorem row_u_292 : (witnessRow 292).u = 19533105792182916722468124309508421340 := by decide
theorem row_log_292 : RowLogBounds 292 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_292, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_292).1
  · simpa only [row_u_292, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_293).2.1

private theorem row_l_293 : (witnessRow 293).l = 19533105792182916722468108805747355491 := by decide
private theorem row_u_293 : (witnessRow 293).u = 19733786824863500168505122677363586731 := by decide
theorem row_log_293 : RowLogBounds 293 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_293, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_293).1
  · simpa only [row_u_293, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_294).2.1

private theorem row_l_294 : (witnessRow 294).l = 19733786824863500168505107067594206816 := by decide
private theorem row_u_294 : (witnessRow 294).u = 19935837688643963074501062119953364411 := by decide
theorem row_log_294 : RowLogBounds 294 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_294, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_294).1
  · simpa only [row_u_294, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_295).2.1

private theorem row_l_295 : (witnessRow 295).l = 19935837688643963074501046403814483766 := by decide
private theorem row_u_295 : (witnessRow 295).u = 20139263042813760812768728151137390049 := by decide
theorem row_log_295 : RowLogBounds 295 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_295, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_295).1
  · simpa only [row_u_295, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_296).2.1

theorem block_036_all_rows (i : ℕ)
    (hlo : 288 ≤ i) (hhi : i < 296) : RowLogBounds i := by
  interval_cases i <;> first
    | exact row_log_288
    | exact row_log_289
    | exact row_log_290
    | exact row_log_291
    | exact row_log_292
    | exact row_log_293
    | exact row_log_294
    | exact row_log_295

#print axioms block_036_all_rows
end GPT6RealPanelLog
