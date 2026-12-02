import PanelLogBase
import RealNodePair_008
import RealNodePair_009
/-! Original 617-cell real log certificate: block 008, rows 64-71.
Each row value and both true endpoint inequalities are checked by Lean.
Python only generated the proof obligations; it is not trusted. -/
namespace GPT6RealPanelLog
open GPT6WitnessBridge FearlessGridWitness
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
private theorem row_l_064 : (witnessRow 64).l = 203567462498186593807624111354028110 := by decide
private theorem row_u_064 : (witnessRow 64).u = 213259561113603566453623950866644341 := by decide
theorem row_log_064 : RowLogBounds 64 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_064, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_064).1
  · simpa only [row_u_064, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_065).2.1

private theorem row_l_065 : (witnessRow 65).l = 213259561113603566453623855411750290 := by decide
private theorem row_u_065 : (witnessRow 65).u = 223254513543619739430682098777043090 := by decide
theorem row_log_065 : RowLogBounds 65 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_065, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_065).1
  · simpa only [row_u_065, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_066).2.1

private theorem row_l_066 : (witnessRow 66).l = 223254513543619739430682000071847103 := by decide
private theorem row_u_066 : (witnessRow 66).u = 233556979077690485051584161427775831 := by decide
theorem row_log_066 : RowLogBounds 66 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_066, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_066).1
  · simpa only [row_u_066, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_067).2.1

private theorem row_l_067 : (witnessRow 67).l = 233556979077690485051584058432311002 := by decide
private theorem row_u_067 : (witnessRow 67).u = 244171617005271175629115652692584510 := by decide
theorem row_log_067 : RowLogBounds 67 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_067, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_067).1
  · simpa only [row_u_067, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_068).2.1

private theorem row_l_068 : (witnessRow 68).l = 244171617005271175629115541271795166 := by decide
private theorem row_u_068 : (witnessRow 68).u = 255103086615817183476062086489053851 := by decide
theorem row_log_068 : RowLogBounds 68 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_068, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_068).1
  · simpa only [row_u_068, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_069).2.1

private theorem row_l_069 : (witnessRow 69).l = 255103086615817183476061950575086732 := by decide
private theorem row_u_069 : (witnessRow 69).u = 266356047198783880905208976903861531 := by decide
theorem row_log_069 : RowLogBounds 69 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_069, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_069).1
  · simpa only [row_u_069, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_070).2.1

private theorem row_l_070 : (witnessRow 70).l = 266356047198783880905208756476410722 := by decide
private theorem row_u_070 : (witnessRow 70).u = 277935158043626640229341837109837796 := by decide
theorem row_log_070 : RowLogBounds 70 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_070, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_070).1
  · simpa only [row_u_070, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_071).2.1

private theorem row_l_071 : (witnessRow 71).l = 277935158043626640229341609517030846 := by decide
private theorem row_u_071 : (witnessRow 71).u = 289845078439800833761246181346320826 := by decide
theorem row_log_071 : RowLogBounds 71 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_071, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_071).1
  · simpa only [row_u_071, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_072).2.1

theorem block_008_all_rows (i : ℕ)
    (hlo : 64 ≤ i) (hhi : i < 72) : RowLogBounds i := by
  interval_cases i <;> first
    | exact row_log_064
    | exact row_log_065
    | exact row_log_066
    | exact row_log_067
    | exact row_log_068
    | exact row_log_069
    | exact row_log_070
    | exact row_log_071

#print axioms block_008_all_rows
end GPT6RealPanelLog
