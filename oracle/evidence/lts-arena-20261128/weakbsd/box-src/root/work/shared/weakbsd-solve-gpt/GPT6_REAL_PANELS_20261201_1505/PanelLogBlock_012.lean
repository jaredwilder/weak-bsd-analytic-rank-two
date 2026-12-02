import PanelLogBase
import RealNodePair_012
import RealNodePair_013
/-! Original 617-cell real log certificate: block 012, rows 96-103.
Each row value and both true endpoint inequalities are checked by Lean.
Python only generated the proof obligations; it is not trusted. -/
namespace GPT6RealPanelLog
open GPT6WitnessBridge FearlessGridWitness
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
private theorem row_l_096 : (witnessRow 96).l = 687040185931379754100731272356291742 := by decide
private theorem row_u_096 : (witnessRow 96).u = 708734614183835804482215137925803919 := by decide
theorem row_log_096 : RowLogBounds 96 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_096, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_096).1
  · simpa only [row_u_096, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_097).2.1

private theorem row_l_097 : (witnessRow 97).l = 708734614183835804482214713123742325 := by decide
private theorem row_u_097 : (witnessRow 97).u = 730880993513462969203893431793059671 := by decide
theorem row_log_097 : RowLogBounds 97 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_097, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_097).1
  · simpa only [row_u_097, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_098).2.1

private theorem row_l_098 : (witnessRow 98).l = 730880993513462969203892998181163027 := by decide
private theorem row_u_098 : (witnessRow 98).u = 753483983209716620578552083905124062 := by decide
theorem row_log_098 : RowLogBounds 98 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_098, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_098).1
  · simpa only [row_u_098, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_099).2.1

private theorem row_l_099 : (witnessRow 99).l = 753483983209716620578551641368463227 := by decide
private theorem row_u_099 : (witnessRow 99).u = 776548242562052130918976608121980394 := by decide
theorem row_log_099 : RowLogBounds 99 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_099, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_099).1
  · simpa only [row_u_099, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_100).2.1

private theorem row_l_100 : (witnessRow 100).l = 776548242562052130918976156452317396 := by decide
private theorem row_u_100 : (witnessRow 100).u = 800078430859924872537952518304922412 := by decide
theorem row_log_100 : RowLogBounds 100 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_100, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_100).1
  · simpa only [row_u_100, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_101).2.1

private theorem row_l_101 : (witnessRow 101).l = 800078430859924872537952056878877405 := by decide
private theorem row_u_101 : (witnessRow 101).u = 824079207392790217748265328321059670 := by decide
theorem row_log_101 : RowLogBounds 101 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_101, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_101).1
  · simpa only [row_u_101, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_102).2.1

private theorem row_l_102 : (witnessRow 102).l = 824079207392790217748264854765759233 := by decide
private theorem row_u_102 : (witnessRow 102).u = 848555231450103538862700552061977911 := by decide
theorem row_log_102 : RowLogBounds 102 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_102, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_102).1
  · simpa only [row_u_102, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_103).2.1

private theorem row_l_103 : (witnessRow 103).l = 848555231450103538862700056998587617 := by decide
private theorem row_u_103 : (witnessRow 103).u = 873511162321320208194043703517244183 := by decide
theorem row_log_103 : RowLogBounds 103 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_103, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_103).1
  · simpa only [row_u_103, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_104).2.1

theorem block_012_all_rows (i : ℕ)
    (hlo : 96 ≤ i) (hhi : i < 104) : RowLogBounds i := by
  interval_cases i <;> first
    | exact row_log_096
    | exact row_log_097
    | exact row_log_098
    | exact row_log_099
    | exact row_log_100
    | exact row_log_101
    | exact row_log_102
    | exact row_log_103

#print axioms block_012_all_rows
end GPT6RealPanelLog
