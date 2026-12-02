import PanelLogBase
import RealNodePair_054
import RealNodePair_055
/-! Original 617-cell real log certificate: block 054, rows 432-439.
Each row value and both true endpoint inequalities are checked by Lean.
Python only generated the proof obligations; it is not trusted. -/
namespace GPT6RealPanelLog
open GPT6WitnessBridge FearlessGridWitness
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
private theorem row_l_432 : (witnessRow 432).l = 62606536942996980092429124616216930462 := by decide
private theorem row_u_432 : (witnessRow 432).u = 63042311743727284324684846354915685325 := by decide
theorem row_log_432 : RowLogBounds 432 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_432, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_432).1
  · simpa only [row_u_432, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_433).2.1

private theorem row_l_433 : (witnessRow 433).l = 63042311743727284324684795566007396223 := by decide
private theorem row_u_433 : (witnessRow 433).u = 63480104016791764768376645040250895644 := by decide
theorem row_log_433 : RowLogBounds 433 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_433, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_433).1
  · simpa only [row_u_433, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_434).2.1

private theorem row_l_434 : (witnessRow 434).l = 63480104016791764768376594016480915833 := by decide
private theorem row_u_434 : (witnessRow 434).u = 63919918421479876795817356740670575322 := by decide
theorem row_log_434 : RowLogBounds 434 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_434, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_434).1
  · simpa only [row_u_434, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_435).2.1

private theorem row_l_435 : (witnessRow 435).l = 63919918421479876795817305481497125113 := by decide
private theorem row_u_435 : (witnessRow 435).u = 64361759617081075779319766970034360135 := by decide
theorem row_log_435 : RowLogBounds 435 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_435, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_435).1
  · simpa only [row_u_435, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_436).2.1

private theorem row_l_436 : (witnessRow 436).l = 64361759617081075779319715474915659167 := by decide
private theorem row_u_436 : (witnessRow 436).u = 64805632262884817091196661242201885903 := by decide
theorem row_log_436 : RowLogBounds 436 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_436, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_436).1
  · simpa only [row_u_436, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_437).2.1

private theorem row_l_437 : (witnessRow 437).l = 64805632262884817091196609510596153807 := by decide
private theorem row_u_437 : (witnessRow 437).u = 65251541018180556103760825071032787729 := by decide
theorem row_log_437 : RowLogBounds 437 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_437, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_437).1
  · simpa only [row_u_437, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_438).2.1

private theorem row_l_438 : (witnessRow 438).l = 65251541018180556103760773102398244826 := by decide
private theorem row_u_438 : (witnessRow 438).u = 65699490542257748189325043970386701425 := by decide
theorem row_log_438 : RowLogBounds 438 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_438, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_438).1
  · simpa only [row_u_438, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_439).2.1

private theorem row_l_439 : (witnessRow 439).l = 65699490542257748189324991764181567345 := by decide
private theorem row_u_439 : (witnessRow 439).u = 66149485494405848720202103454123262787 := by decide
theorem row_log_439 : RowLogBounds 439 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_439, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_439).1
  · simpa only [row_u_439, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_440).2.1

theorem block_054_all_rows (i : ℕ)
    (hlo : 432 ≤ i) (hhi : i < 440) : RowLogBounds i := by
  interval_cases i <;> first
    | exact row_log_432
    | exact row_log_433
    | exact row_log_434
    | exact row_log_435
    | exact row_log_436
    | exact row_log_437
    | exact row_log_438
    | exact row_log_439

#print axioms block_054_all_rows
end GPT6RealPanelLog
