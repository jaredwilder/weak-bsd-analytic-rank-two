import PanelLogBase
import RealNodePair_000
import RealNodePair_001
/-! Original 617-cell real log certificate: block 000, rows 0-7.
Each row value and both true endpoint inequalities are checked by Lean.
Python only generated the proof obligations; it is not trusted. -/
namespace GPT6RealPanelLog
open GPT6WitnessBridge FearlessGridWitness
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
private theorem row_l_000 : (witnessRow 0).l = 0 := by decide
private theorem row_u_000 : (witnessRow 0).u = 776548242562052130918976605929 := by decide
theorem row_log_000 : RowLogBounds 0 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_000, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_000).1
  · simpa only [row_u_000, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_001).2.1

private theorem row_l_001 : (witnessRow 1).l = 776548242562052130918976605928 := by decide
private theorem row_u_001 : (witnessRow 1).u = 6212385940496417047351812847431 := by decide
theorem row_log_001 : RowLogBounds 1 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_001, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_001).1
  · simpa only [row_u_001, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_002).2.1

private theorem row_l_002 : (witnessRow 2).l = 6212385940496417047351812847430 := by decide
private theorem row_u_002 : (witnessRow 2).u = 20966802549175407534812368360077 := by decide
theorem row_log_002 : RowLogBounds 2 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_002, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_002).1
  · simpa only [row_u_002, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_003).2.1

private theorem row_l_003 : (witnessRow 3).l = 20966802549175407534812368360076 := by decide
private theorem row_u_003 : (witnessRow 3).u = 49699087523971336378814502779442 := by decide
theorem row_log_003 : RowLogBounds 3 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_003, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_003).1
  · simpa only [row_u_003, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_004).2.1

private theorem row_l_004 : (witnessRow 4).l = 49699087523971336378814502779441 := by decide
private theorem row_u_004 : (witnessRow 4).u = 97068530320256516364872075741096 := by decide
theorem row_log_004 : RowLogBounds 4 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_004, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_004).1
  · simpa only [row_u_004, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_005).2.1

private theorem row_l_005 : (witnessRow 5).l = 97068530320256516364872075741095 := by decide
private theorem row_u_005 : (witnessRow 5).u = 167734420393403260278498946880614 := by decide
theorem row_log_005 : RowLogBounds 5 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_005, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_005).1
  · simpa only [row_u_005, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_006).2.1

private theorem row_l_006 : (witnessRow 6).l = 167734420393403260278498946880613 := by decide
private theorem row_u_006 : (witnessRow 6).u = 266356047198783880905208975833568 := by decide
theorem row_log_006 : RowLogBounds 6 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_006, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_006).1
  · simpa only [row_u_006, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_007).2.1

private theorem row_l_007 : (witnessRow 7).l = 266356047198783880905208975833566 := by decide
private theorem row_u_007 : (witnessRow 7).u = 397592700191770691030516022235529 := by decide
theorem row_log_007 : RowLogBounds 7 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_007, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_007).1
  · simpa only [row_u_007, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_008).2.1

theorem block_000_all_rows (i : ℕ)
    (hlo : 0 ≤ i) (hhi : i < 8) : RowLogBounds i := by
  interval_cases i <;> first
    | exact row_log_000
    | exact row_log_001
    | exact row_log_002
    | exact row_log_003
    | exact row_log_004
    | exact row_log_005
    | exact row_log_006
    | exact row_log_007

#print axioms block_000_all_rows
end GPT6RealPanelLog
