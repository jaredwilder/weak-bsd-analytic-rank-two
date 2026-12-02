import PanelLogBase
import RealNodePair_010
import RealNodePair_011
/-! Original 617-cell real log certificate: block 010, rows 80-87.
Each row value and both true endpoint inequalities are checked by Lean.
Python only generated the proof obligations; it is not trusted. -/
namespace GPT6RealPanelLog
open GPT6WitnessBridge FearlessGridWitness
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
private theorem row_l_080 : (witnessRow 80).l = 397592700191770691030515734689355990 := by decide
private theorem row_u_080 : (witnessRow 80).u = 412689574575419546507711847869925030 := by decide
theorem row_log_080 : RowLogBounds 80 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_080, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_080).1
  · simpa only [row_u_080, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_081).2.1

private theorem row_l_081 : (witnessRow 81).l = 412689574575419546507711551651633737 := by decide
private theorem row_u_081 : (witnessRow 81).u = 428163851404953559320534294732006208 := by decide
theorem row_log_081 : RowLogBounds 81 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_081, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_081).1
  · simpa only [row_u_081, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_082).2.1

private theorem row_l_082 : (witnessRow 82).l = 428163851404953559320533991154534694 := by decide
private theorem row_u_082 : (witnessRow 82).u = 444020189969828101781768878084642857 := by decide
theorem row_log_082 : RowLogBounds 82 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_082, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_082).1
  · simpa only [row_u_082, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_083).2.1

private theorem row_l_083 : (witnessRow 83).l = 444020189969828101781768567057694417 := by decide
private theorem row_u_083 : (witnessRow 83).u = 460263249559498546204201111787470536 := by decide
theorem row_log_083 : RowLogBounds 83 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_083, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_083).1
  · simpa only [row_u_083, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_084).2.1

private theorem row_l_084 : (witnessRow 84).l = 460263249559498546204200793220748487 := by decide
private theorem row_u_084 : (witnessRow 84).u = 476897689463420264900616509700124822 := by decide
theorem row_log_084 : RowLogBounds 84 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_084, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_084).1
  · simpa only [row_u_084, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_085).2.1

private theorem row_l_085 : (witnessRow 85).l = 476897689463420264900616183503332477 := by decide
private theorem row_u_085 : (witnessRow 85).u = 493928168971048630183800585682241292 := by decide
theorem row_log_085 : RowLogBounds 85 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_085, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_085).1
  · simpa only [row_u_085, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_086).2.1

private theorem row_l_086 : (witnessRow 86).l = 493928168971048630183800251765081958 := by decide
private theorem row_u_086 : (witnessRow 86).u = 511359347371839014366538853593455525 := by decide
theorem row_log_086 : RowLogBounds 86 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_086, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_086).1
  · simpa only [row_u_086, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_087).2.1

private theorem row_l_087 : (witnessRow 87).l = 511359347371839014366538511865632513 := by decide
private theorem row_u_087 : (witnessRow 87).u = 529195883955246789761616827293403077 := by decide
theorem row_log_087 : RowLogBounds 87 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_087, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_087).1
  · simpa only [row_u_087, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_088).2.1

theorem block_010_all_rows (i : ℕ)
    (hlo : 80 ≤ i) (hhi : i < 88) : RowLogBounds i := by
  interval_cases i <;> first
    | exact row_log_080
    | exact row_log_081
    | exact row_log_082
    | exact row_log_083
    | exact row_log_084
    | exact row_log_085
    | exact row_log_086
    | exact row_log_087

#print axioms block_010_all_rows
end GPT6RealPanelLog
