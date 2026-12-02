import PanelLogBase
import RealNodePair_023
import RealNodePair_024
/-! Original 617-cell real log certificate: block 023, rows 184-191.
Each row value and both true endpoint inequalities are checked by Lean.
Python only generated the proof obligations; it is not trusted. -/
namespace GPT6RealPanelLog
open GPT6WitnessBridge FearlessGridWitness
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
private theorem row_l_184 : (witnessRow 184).l = 4837510383233273997768284639741544410 := by decide
private theorem row_u_184 : (witnessRow 184).u = 4916812266311953323429865271273776632 := by decide
theorem row_log_184 : RowLogBounds 184 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_184, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_184).1
  · simpa only [row_u_184, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_185).2.1

private theorem row_l_185 : (witnessRow 185).l = 4916812266311953323429861408268510997 := by decide
private theorem row_u_185 : (witnessRow 185).u = 4996976117939876526956762145483768655 := by decide
theorem row_log_185 : RowLogBounds 185 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_185, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_185).1
  · simpa only [row_u_185, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_186).2.1

private theorem row_l_186 : (witnessRow 186).l = 4996976117939876526956758240603413028 := by decide
private theorem row_u_186 : (witnessRow 186).u = 5078006597406498980661764597587073419 := by decide
theorem row_log_186 : RowLogBounds 186 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_186, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_186).1
  · simpa only [row_u_186, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_187).2.1

private theorem row_l_187 : (witnessRow 187).l = 5078006597406498980661760650605886117 := by decide
private theorem row_u_187 : (witnessRow 187).u = 5159908364001276056857658141443326534 := by decide
theorem row_log_187 : RowLogBounds 187 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_187, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_187).1
  · simpa only [row_u_187, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_188).2.1

private theorem row_l_188 : (witnessRow 188).l = 5159908364001276056857654152135565873 := by decide
private theorem row_u_188 : (witnessRow 188).u = 5242686077013663127857228290912163619 := by decide
theorem row_log_188 : RowLogBounds 188 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_188, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_188).1
  · simpa only [row_u_188, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_189).2.1

private theorem row_l_189 : (witnessRow 189).l = 5242686077013663127857224259052087793 := by decide
private theorem row_u_189 : (witnessRow 189).u = 5326344395733115565973260559853220160 := by decide
theorem row_log_189 : RowLogBounds 189 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_189, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_189).1
  · simpa only [row_u_189, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_190).2.1

private theorem row_l_190 : (witnessRow 190).l = 5326344395733115565973256485215087485 := by decide
private theorem row_u_190 : (witnessRow 190).u = 5410887979449088743518540462126131772 := by decide
theorem row_log_190 : RowLogBounds 190 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_190, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_190).1
  · simpa only [row_u_190, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_191).2.1

private theorem row_l_191 : (witnessRow 191).l = 5410887979449088743518536344484200523 := by decide
private theorem row_u_191 : (witnessRow 191).u = 5496321487451038032805853511590534029 := by decide
theorem row_log_191 : RowLogBounds 191 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_191, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_191).1
  · simpa only [row_u_191, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_192).2.1

theorem block_023_all_rows (i : ℕ)
    (hlo : 184 ≤ i) (hhi : i < 192) : RowLogBounds i := by
  interval_cases i <;> first
    | exact row_log_184
    | exact row_log_185
    | exact row_log_186
    | exact row_log_187
    | exact row_log_188
    | exact row_log_189
    | exact row_log_190
    | exact row_log_191

#print axioms block_023_all_rows
end GPT6RealPanelLog
