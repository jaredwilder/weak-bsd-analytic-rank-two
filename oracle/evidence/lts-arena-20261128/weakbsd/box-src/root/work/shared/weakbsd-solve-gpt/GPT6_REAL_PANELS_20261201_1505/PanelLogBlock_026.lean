import PanelLogBase
import RealNodePair_026
import RealNodePair_027
/-! Original 617-cell real log certificate: block 026, rows 208-215.
Each row value and both true endpoint inequalities are checked by Lean.
Python only generated the proof obligations; it is not trusted. -/
namespace GPT6RealPanelLog
open GPT6WitnessBridge FearlessGridWitness
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
private theorem row_l_208 : (witnessRow 208).l = 6988089298570561665552344682725151348 := by decide
private theorem row_u_208 : (witnessRow 208).u = 7089364390720776818310409803945048548 := by decide
theorem row_log_208 : RowLogBounds 208 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_208, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_208).1
  · simpa only [row_u_208, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_209).2.1

private theorem row_l_209 : (witnessRow 209).l = 7089364390720776818310404616602500572 := by decide
private theorem row_u_209 : (witnessRow 209).u = 7191613274367164784440642376405068042 := by decide
theorem row_log_209 : RowLogBounds 209 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_209, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_209).1
  · simpa only [row_u_209, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_210).2.1

private theorem row_l_210 : (witnessRow 210).l = 7191613274367164784440636424712138859 := by decide
private theorem row_u_210 : (witnessRow 210).u = 7294840608799180936255832855993448547 := by decide
theorem row_log_210 : RowLogBounds 210 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_210, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_210).1
  · simpa only [row_u_210, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_211).2.1

private theorem row_l_211 : (witnessRow 211).l = 7294840608799180936255826825845050617 := by decide
private theorem row_u_211 : (witnessRow 211).u = 7399051053306280646068766759857506475 := by decide
theorem row_log_211 : RowLogBounds 211 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_211, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_211).1
  · simpa only [row_u_211, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_212).2.1

private theorem row_l_212 : (witnessRow 212).l = 7399051053306280646068760672415858839 := by decide
private theorem row_u_212 : (witnessRow 212).u = 7504249267177919286192229601965621376 := by decide
theorem row_log_212 : RowLogBounds 212 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_212, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_212).1
  · simpa only [row_u_212, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_213).2.1

private theorem row_l_213 : (witnessRow 213).l = 7504249267177919286192223456959833860 := by decide
private theorem row_u_213 : (witnessRow 213).u = 7610439909703552228939006896177428721 := by decide
theorem row_log_213 : RowLogBounds 213 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_213, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_213).1
  · simpa only [row_u_213, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_214).2.1

private theorem row_l_214 : (witnessRow 214).l = 7610439909703552228939000693336611313 := by decide
private theorem row_u_214 : (witnessRow 214).u = 7717627640172634846621884156352564134 := by decide
theorem row_log_214 : RowLogBounds 214 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_214, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_214).1
  · simpa only [row_u_214, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_215).2.1

private theorem row_l_215 : (witnessRow 215).l = 7717627640172634846621877895405826817 := by decide
private theorem row_u_215 : (witnessRow 215).u = 7825817117874622511553646896350663244 := by decide
theorem row_log_215 : RowLogBounds 215 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_215, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_215).1
  · simpa only [row_u_215, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_216).2.1

theorem block_026_all_rows (i : ℕ)
    (hlo : 208 ≤ i) (hhi : i < 216) : RowLogBounds i := by
  interval_cases i <;> first
    | exact row_log_208
    | exact row_log_209
    | exact row_log_210
    | exact row_log_211
    | exact row_log_212
    | exact row_log_213
    | exact row_log_214
    | exact row_log_215

#print axioms block_026_all_rows
end GPT6RealPanelLog
