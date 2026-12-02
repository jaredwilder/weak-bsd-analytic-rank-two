import PanelLogBase
import RealNodePair_030
import RealNodePair_031
/-! Original 617-cell real log certificate: block 030, rows 240-247.
Each row value and both true endpoint inequalities are checked by Lean.
Python only generated the proof obligations; it is not trusted. -/
namespace GPT6RealPanelLog
open GPT6WitnessBridge FearlessGridWitness
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
private theorem row_l_240 : (witnessRow 240).l = 10735002905177808657823924835562106470 := by decide
private theorem row_u_240 : (witnessRow 240).u = 10869750332775418505633124378218742865 := by decide
theorem row_log_240 : RowLogBounds 240 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_240, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_240).1
  · simpa only [row_u_240, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_241).2.1

private theorem row_l_241 : (witnessRow 241).l = 10869750332775418505633116506576396002 := by decide
private theorem row_u_241 : (witnessRow 241).u = 11005620649131773080823624958413249500 := by decide
theorem row_log_241 : RowLogBounds 241 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_241, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_241).1
  · simpa only [row_u_241, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_242).2.1

private theorem row_l_242 : (witnessRow 242).l = 11005620649131773080823617004984113825 := by decide
private theorem row_u_242 : (witnessRow 242).u = 11142618513536327755708219892866797949 := by decide
theorem row_log_242 : RowLogBounds 242 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_242, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_242).1
  · simpa only [row_u_242, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_243).2.1

private theorem row_l_243 : (witnessRow 243).l = 11142618513536327755708211806825524486 := by decide
private theorem row_u_243 : (witnessRow 243).u = 11280748585278537902599694696135972318 := by decide
theorem row_log_243 : RowLogBounds 243 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_243, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_243).1
  · simpa only [row_u_243, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_244).2.1

private theorem row_l_244 : (witnessRow 244).l = 11280748585278537902599686283266491486 := by decide
private theorem row_u_244 : (witnessRow 244).u = 11420015523647858893810834884754662410 := by decide
theorem row_log_244 : RowLogBounds 244 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_244, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_244).1
  · simpa only [row_u_244, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_245).2.1

private theorem row_l_245 : (witnessRow 245).l = 11420015523647858893810825433626822143 := by decide
private theorem row_u_245 : (witnessRow 245).u = 11560423987933746101654425964398402497 := by decide
theorem row_log_245 : RowLogBounds 245 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_245, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_245).1
  · simpa only [row_u_245, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_246).2.1

private theorem row_l_246 : (witnessRow 246).l = 11560423987933746101654416401708049852 := by decide
private theorem row_u_246 : (witnessRow 246).u = 11701978637425654898443253453341664948 := by decide
theorem row_log_246 : RowLogBounds 246 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_246, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_246).1
  · simpa only [row_u_246, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_247).2.1

private theorem row_l_247 : (witnessRow 247).l = 11701978637425654898443243812747843070 := by decide
private theorem row_u_247 : (witnessRow 247).u = 11844684131413040656490102865616448618 := by decide
theorem row_log_247 : RowLogBounds 247 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_247, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_247).1
  · simpa only [row_u_247, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_248).2.1

theorem block_030_all_rows (i : ℕ)
    (hlo : 240 ≤ i) (hhi : i < 248) : RowLogBounds i := by
  interval_cases i <;> first
    | exact row_log_240
    | exact row_log_241
    | exact row_log_242
    | exact row_log_243
    | exact row_log_244
    | exact row_log_245
    | exact row_log_246
    | exact row_log_247

#print axioms block_030_all_rows
end GPT6RealPanelLog
