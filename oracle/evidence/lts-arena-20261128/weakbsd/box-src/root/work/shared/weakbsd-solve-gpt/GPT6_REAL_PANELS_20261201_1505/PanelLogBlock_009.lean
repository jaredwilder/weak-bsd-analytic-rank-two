import PanelLogBase
import RealNodePair_009
import RealNodePair_010
/-! Original 617-cell real log certificate: block 009, rows 72-79.
Each row value and both true endpoint inequalities are checked by Lean.
Python only generated the proof obligations; it is not trusted. -/
namespace GPT6RealPanelLog
open GPT6WitnessBridge FearlessGridWitness
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
private theorem row_l_072 : (witnessRow 72).l = 289845078439800833761245947297300544 := by decide
private theorem row_u_072 : (witnessRow 72).u = 302090467676761833813707523477003593 := by decide
theorem row_log_072 : RowLogBounds 72 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_072, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_072).1
  · simpa only [row_u_072, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_073).2.1

private theorem row_l_073 : (witnessRow 73).l = 302090467676761833813707282881473292 := by decide
private theorem row_u_073 : (witnessRow 73).u = 314675985043965012699511377361521677 := by decide
theorem row_log_073 : RowLogBounds 73 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_073, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_073).1
  · simpa only [row_u_073, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_074).2.1

private theorem row_l_074 : (witnessRow 74).l = 314675985043965012699511130129184668 := by decide
private theorem row_u_074 : (witnessRow 74).u = 327606289830865742731443256859510639 := by decide
theorem row_log_074 : RowLogBounds 74 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_074, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_074).1
  · simpa only [row_u_074, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_075).2.1

private theorem row_l_075 : (witnessRow 75).l = 327606289830865742731443002900070230 := by decide
private theorem row_u_075 : (witnessRow 75).u = 340886041326919396222288675830606056 := by decide
theorem row_log_075 : RowLogBounds 75 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_075, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_075).1
  · simpa only [row_u_075, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_076).2.1

private theorem row_l_076 : (witnessRow 76).l = 340886041326919396222288415053765559 := by decide
private theorem row_u_076 : (witnessRow 76).u = 354519898821581345484833148134443501 := by decide
theorem row_log_076 : RowLogBounds 76 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_076, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_076).1
  · simpa only [row_u_076, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_077).2.1

private theorem row_l_077 : (witnessRow 77).l = 354519898821581345484832880449906225 := by decide
private theorem row_u_077 : (witnessRow 77).u = 368512521604306962831862187630658549 := by decide
theorem row_log_077 : RowLogBounds 77 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_077, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_077).1
  · simpa only [row_u_077, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_078).2.1

private theorem row_l_078 : (witnessRow 78).l = 368512521604306962831861912948127803 := by decide
private theorem row_u_078 : (witnessRow 78).u = 382868568964551620576161308178886778 := by decide
theorem row_log_078 : RowLogBounds 78 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_078, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_078).1
  · simpa only [row_u_078, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_079).2.1

private theorem row_l_079 : (witnessRow 79).l = 382868568964551620576161026408065873 := by decide
private theorem row_u_079 : (witnessRow 79).u = 397592700191770691030516023638763744 := by decide
theorem row_log_079 : RowLogBounds 79 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_079, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_079).1
  · simpa only [row_u_079, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_080).2.1

theorem block_009_all_rows (i : ℕ)
    (hlo : 72 ≤ i) (hhi : i < 80) : RowLogBounds i := by
  interval_cases i <;> first
    | exact row_log_072
    | exact row_log_073
    | exact row_log_074
    | exact row_log_075
    | exact row_log_076
    | exact row_log_077
    | exact row_log_078
    | exact row_log_079

#print axioms block_009_all_rows
end GPT6RealPanelLog
