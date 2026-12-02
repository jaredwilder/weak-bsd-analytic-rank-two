import PanelLogBase
import RealNodePair_019
import RealNodePair_020
/-! Original 617-cell real log certificate: block 019, rows 152-159.
Each row value and both true endpoint inequalities are checked by Lean.
Python only generated the proof obligations; it is not trusted. -/
namespace GPT6RealPanelLog
open GPT6WitnessBridge FearlessGridWitness
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
private theorem row_l_152 : (witnessRow 152).l = 2727088330615355169778307320430124720 := by decide
private theorem row_u_152 : (witnessRow 152).u = 2781267324950666984900395485597638629 := by decide
theorem row_log_152 : RowLogBounds 152 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_152, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_152).1
  · simpa only [row_u_152, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_153).2.1

private theorem row_l_153 : (witnessRow 153).l = 2781267324950666984900393371842424264 := by decide
private theorem row_u_153 : (witnessRow 153).u = 2836159190572650763878665185075548231 := by decide
theorem row_log_153 : RowLogBounds 153 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_153, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_153).1
  · simpa only [row_u_153, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_154).2.1

private theorem row_l_154 : (witnessRow 154).l = 2836159190572650763878663043599250088 := by decide
private theorem row_u_154 : (witnessRow 154).u = 2891768586770761879025904018938213063 := by decide
theorem row_log_154 : RowLogBounds 154 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_154, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_154).1
  · simpa only [row_u_154, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_155).2.1

private theorem row_l_155 : (witnessRow 155).l = 2891768586770761879025901849560237706 := by decide
private theorem row_u_155 : (witnessRow 155).u = 2948100172834455702654897501045268641 := by decide
theorem row_log_155 : RowLogBounds 155 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_155, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_155).1
  · simpa only [row_u_155, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_156).2.1

private theorem row_l_156 : (witnessRow 156).l = 2948100172834455702654895303585022721 := by decide
private theorem row_u_156 : (witnessRow 156).u = 3005158608053187607078431145256350565 := by decide
theorem row_log_156 : RowLogBounds 156 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_156, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_156).1
  · simpa only [row_u_156, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_157).2.1

private theorem row_l_157 : (witnessRow 157).l = 3005158608053187607078428919533240702 := by decide
private theorem row_u_157 : (witnessRow 157).u = 3062948551716412964609290465431094442 := by decide
theorem row_log_157 : RowLogBounds 157 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_157, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_157).1
  · simpa only [row_u_157, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_158).2.1

private theorem row_l_158 : (witnessRow 158).l = 3062948551716412964609288211264527250 := by decide
private theorem row_u_158 : (witnessRow 158).u = 3121474663113587147560260975429135780 := by decide
theorem row_log_158 : RowLogBounds 158 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_158, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_158).1
  · simpa only [row_u_158, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_159).2.1

private theorem row_l_159 : (witnessRow 159).l = 3121474663113587147560258692638517885 := by decide
private theorem row_u_159 : (witnessRow 159).u = 3180741601534165528244128189110110184 := by decide
theorem row_log_159 : RowLogBounds 159 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_159, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_159).1
  · simpa only [row_u_159, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_160).2.1

theorem block_019_all_rows (i : ℕ)
    (hlo : 152 ≤ i) (hhi : i < 160) : RowLogBounds i := by
  interval_cases i <;> first
    | exact row_log_152
    | exact row_log_153
    | exact row_log_154
    | exact row_log_155
    | exact row_log_156
    | exact row_log_157
    | exact row_log_158
    | exact row_log_159

#print axioms block_019_all_rows
end GPT6RealPanelLog
