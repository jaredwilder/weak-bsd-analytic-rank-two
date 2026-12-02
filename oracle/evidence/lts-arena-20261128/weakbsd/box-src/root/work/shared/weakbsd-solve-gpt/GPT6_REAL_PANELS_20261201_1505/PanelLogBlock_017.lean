import PanelLogBase
import RealNodePair_017
import RealNodePair_018
/-! Original 617-cell real log certificate: block 017, rows 136-143.
Each row value and both true endpoint inequalities are checked by Lean.
Python only generated the proof obligations; it is not trusted. -/
namespace GPT6RealPanelLog
open GPT6WitnessBridge FearlessGridWitness
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
private theorem row_l_136 : (witnessRow 136).l = 1953372936042169405032923969169536110 := by decide
private theorem row_u_136 : (witnessRow 136).u = 1996779653156660432994903258785354625 := by decide
theorem row_log_136 : RowLogBounds 136 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_136, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_136).1
  · simpa only [row_u_136, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_137).2.1

private theorem row_l_137 : (witnessRow 137).l = 1996779653156660432994901980816275729 := by decide
private theorem row_u_137 : (witnessRow 137).u = 2040824692926537467808496693083347108 := by decide
theorem row_log_137 : RowLogBounds 137 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_137, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_137).1
  · simpa only [row_u_137, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_138).2.1

private theorem row_l_138 : (witnessRow 138).l = 2040824692926537467808495374614359660 := by decide
private theorem row_u_138 : (witnessRow 138).u = 2085512714641255881786491040315860799 := by decide
theorem row_log_138 : RowLogBounds 138 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_138, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_138).1
  · simpa only [row_u_138, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_139).2.1

private theorem row_l_139 : (witnessRow 139).l = 2085512714641255881786489617303388489 := by decide
private theorem row_u_139 : (witnessRow 139).u = 2130848377590271047241671815231012070 := by decide
theorem row_log_139 : RowLogBounds 139 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_139, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_139).1
  · simpa only [row_u_139, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_140).2.1

private theorem row_l_140 : (witnessRow 140).l = 2130848377590271047241670051788871474 := by decide
private theorem row_u_140 : (witnessRow 140).u = 2176836341063038336486824528966280690 := by decide
theorem row_log_140 : RowLogBounds 140 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_140, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_140).1
  · simpa only [row_u_140, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_141).2.1

private theorem row_l_141 : (witnessRow 141).l = 2176836341063038336486822733777788369 := by decide
private theorem row_u_141 : (witnessRow 141).u = 2223481264349013121834734696878702527 := by decide
theorem row_log_141 : RowLogBounds 141 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_141, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_141).1
  · simpa only [row_u_141, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_142).2.1

private theorem row_l_142 : (witnessRow 142).l = 2223481264349013121834732876136246958 := by decide
private theorem row_u_142 : (witnessRow 142).u = 2270787806737650775598187832860252694 := by decide
theorem row_log_142 : RowLogBounds 142 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_142, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_142).1
  · simpa only [row_u_142, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_143).2.1

private theorem row_l_143 : (witnessRow 143).l = 2270787806737650775598185986383240499 := by decide
private theorem row_u_143 : (witnessRow 143).u = 2318760627518406670089969450770566766 := by decide
theorem row_log_143 : RowLogBounds 143 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_143, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_143).1
  · simpa only [row_u_143, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_144).2.1

theorem block_017_all_rows (i : ℕ)
    (hlo : 136 ≤ i) (hhi : i < 144) : RowLogBounds i := by
  interval_cases i <;> first
    | exact row_log_136
    | exact row_log_137
    | exact row_log_138
    | exact row_log_139
    | exact row_log_140
    | exact row_log_141
    | exact row_log_142
    | exact row_log_143

#print axioms block_017_all_rows
end GPT6RealPanelLog
