import PanelLogBase
import RealNodePair_021
import RealNodePair_022
/-! Original 617-cell real log certificate: block 021, rows 168-175.
Each row value and both true endpoint inequalities are checked by Lean.
Python only generated the proof obligations; it is not trusted. -/
namespace GPT6RealPanelLog
open GPT6WitnessBridge FearlessGridWitness
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
private theorem row_l_168 : (witnessRow 168).l = 3682105996475988369633606345745113787 := by decide
private theorem row_u_168 : (witnessRow 168).u = 3748250046132696283988894564811096886 := by decide
theorem row_log_168 : RowLogBounds 168 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_168, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_168).1
  · simpa only [row_u_168, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_169).2.1

private theorem row_l_169 : (witnessRow 169).l = 3748250046132696283988891985738362660 := by decide
private theorem row_u_169 : (witnessRow 169).u = 3815181515707362119204932077602885546 := by decide
theorem row_log_169 : RowLogBounds 169 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_169, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_169).1
  · simpa only [row_u_169, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_170).2.1

private theorem row_l_170 : (witnessRow 170).l = 3815181515707362119204929467495014434 := by decide
private theorem row_u_170 : (witnessRow 170).u = 3882905064489441247594506946539513570 := by decide
theorem row_log_170 : RowLogBounds 170 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_170, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_170).1
  · simpa only [row_u_170, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_171).2.1

private theorem row_l_171 : (witnessRow 171).l = 3882905064489441247594504303707144880 := by decide
private theorem row_u_171 : (witnessRow 171).u = 3951425351768389041470404685501554863 := by decide
theorem row_log_171 : RowLogBounds 171 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_171, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_171).1
  · simpa only [row_u_171, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_172).2.1

private theorem row_l_172 : (witnessRow 172).l = 3951425351768389041470402003355290122 := by decide
private theorem row_u_172 : (witnessRow 172).u = 4020747036833660873145410808437440217 := by decide
theorem row_log_172 : RowLogBounds 172 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_172, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_172).1
  · simpa only [row_u_172, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_173).2.1

private theorem row_l_173 : (witnessRow 173).l = 4020747036833660873145408060922268792 := by decide
private theorem row_u_173 : (witnessRow 173).u = 4090874778974712114932310829565071120 := by decide
theorem row_log_173 : RowLogBounds 173 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_173, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_173).1
  · simpa only [row_u_173, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_174).2.1

private theorem row_l_174 : (witnessRow 174).l = 4090874778974712114932307916921224020 := by decide
private theorem row_u_174 : (witnessRow 174).u = 4161813237480998139143890264123187009 := by decide
theorem row_log_174 : RowLogBounds 174 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_174, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_174).1
  · simpa only [row_u_174, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_175).2.1

private theorem row_l_175 : (witnessRow 175).l = 4161813237480998139143886819878325751 := by decide
private theorem row_u_175 : (witnessRow 175).u = 4233567071641974318092934621743054382 := by decide
theorem row_log_175 : RowLogBounds 175 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_175, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_175).1
  · simpa only [row_u_175, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_176).2.1

theorem block_021_all_rows (i : ℕ)
    (hlo : 168 ≤ i) (hhi : i < 176) : RowLogBounds i := by
  interval_cases i <;> first
    | exact row_log_168
    | exact row_log_169
    | exact row_log_170
    | exact row_log_171
    | exact row_log_172
    | exact row_log_173
    | exact row_log_174
    | exact row_log_175

#print axioms block_021_all_rows
end GPT6RealPanelLog
