import PanelLogBase
import RealNodePair_025
import RealNodePair_026
/-! Original 617-cell real log certificate: block 025, rows 200-207.
Each row value and both true endpoint inequalities are checked by Lean.
Python only generated the proof obligations; it is not trusted. -/
namespace GPT6RealPanelLog
open GPT6WitnessBridge FearlessGridWitness
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
private theorem row_l_200 : (witnessRow 200).l = 6212385940496417047351808354521044598 := by decide
private theorem row_u_200 : (witnessRow 200).u = 6306038435097643096392772367227105359 := by decide
theorem row_log_200 : RowLogBounds 200 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_200, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_200).1
  · simpa only [row_u_200, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_201).2.1

private theorem row_l_201 : (witnessRow 201).l = 6306038435097643096392767807130471005 := by decide
private theorem row_u_201 : (witnessRow 201).u = 6400627446879398980303620150886383774 := by decide
theorem row_log_201 : RowLogBounds 201 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_201, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_201).1
  · simpa only [row_u_201, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_202).2.1

private theorem row_l_202 : (witnessRow 202).l = 6400627446879398980303615545298227029 := by decide
private theorem row_u_202 : (witnessRow 202).u = 6496157635131140071397141734193208726 := by decide
theorem row_log_202 : RowLogBounds 202 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_202, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_202).1
  · simpa only [row_u_202, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_203).2.1

private theorem row_l_203 : (witnessRow 203).l = 6496157635131140071397137082867410082 := by decide
private theorem row_u_203 : (witnessRow 203).u = 6592633659142321741986122631007501409 := by decide
theorem row_log_203 : RowLogBounds 203 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_203, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_203).1
  · simpa only [row_u_203, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_204).2.1

private theorem row_l_204 : (witnessRow 204).l = 6592633659142321741986117933615617341 := by decide
private theorem row_u_204 : (witnessRow 204).u = 6690060178202399364383348355190328876 := by decide
theorem row_log_204 : RowLogBounds 204 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_204, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_204).1
  · simpa only [row_u_204, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_205).2.1

private theorem row_l_205 : (witnessRow 205).l = 6690060178202399364383343611019840173 := by decide
private theorem row_u_205 : (witnessRow 205).u = 6788441851600828310901604420608083811 := by decide
theorem row_log_205 : RowLogBounds 205 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_205, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_205).1
  · simpa only [row_u_205, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_206).2.1

private theorem row_l_206 : (witnessRow 206).l = 6788441851600828310901599627255004705 := by decide
private theorem row_u_206 : (witnessRow 206).u = 6887783338627063953853676341150554846 := by decide
theorem row_log_206 : RowLogBounds 206 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_206, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_206).1
  · simpa only [row_u_206, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_207).2.1

private theorem row_l_207 : (witnessRow 207).l = 6887783338627063953853671489154148500 := by decide
private theorem row_u_207 : (witnessRow 207).u = 6988089298570561665552349630805006794 := by decide
theorem row_log_207 : RowLogBounds 207 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_207, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_207).1
  · simpa only [row_u_207, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_208).2.1

theorem block_025_all_rows (i : ℕ)
    (hlo : 200 ≤ i) (hhi : i < 208) : RowLogBounds i := by
  interval_cases i <;> first
    | exact row_log_200
    | exact row_log_201
    | exact row_log_202
    | exact row_log_203
    | exact row_log_204
    | exact row_log_205
    | exact row_log_206
    | exact row_log_207

#print axioms block_025_all_rows
end GPT6RealPanelLog
