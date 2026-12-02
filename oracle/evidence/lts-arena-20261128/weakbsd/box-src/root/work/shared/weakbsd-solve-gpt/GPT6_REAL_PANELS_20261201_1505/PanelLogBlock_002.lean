import PanelLogBase
import RealNodePair_002
import RealNodePair_003
/-! Original 617-cell real log certificate: block 002, rows 16-23.
Each row value and both true endpoint inequalities are checked by Lean.
Python only generated the proof obligations; it is not trusted. -/
namespace GPT6RealPanelLog
open GPT6WitnessBridge FearlessGridWitness
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
private theorem row_l_016 : (witnessRow 16).l = 3180741601534165528244128177884227 := by decide
private theorem row_u_016 : (witnessRow 16).u = 3815181515707362119204932064928031 := by decide
theorem row_log_016 : RowLogBounds 16 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_016, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_016).1
  · simpa only [row_u_016, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_017).2.1

private theorem row_l_017 : (witnessRow 17).l = 3815181515707362119204932064928030 := by decide
private theorem row_u_017 : (witnessRow 17).u = 4528829350621888027519471565776568 := by decide
theorem row_log_017 : RowLogBounds 17 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_017, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_017).1
  · simpa only [row_u_017, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_018).2.1

private theorem row_l_018 : (witnessRow 18).l = 4528829350621888027519471565776566 := by decide
private theorem row_u_018 : (witnessRow 18).u = 5326344395733115565973260540065411 := by decide
theorem row_log_018 : RowLogBounds 18 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_018, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_018).1
  · simpa only [row_u_018, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_019).2.1

private theorem row_l_019 : (witnessRow 19).l = 5326344395733115565973260540065409 := by decide
private theorem row_u_019 : (witnessRow 19).u = 6212385940496417047351812847430134 := by decide
theorem row_log_019 : RowLogBounds 19 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_019, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_019).1
  · simpa only [row_u_019, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_020).2.1

private theorem row_l_020 : (witnessRow 20).l = 6212385940496417047351812847430132 := by decide
private theorem row_u_020 : (witnessRow 20).u = 7191613274367164784440642347506308 := by decide
theorem row_log_020 : RowLogBounds 20 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_020, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_020).1
  · simpa only [row_u_020, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_021).2.1

private theorem row_l_021 : (witnessRow 21).l = 7191613274367164784440642347506306 := by decide
private theorem row_u_021 : (witnessRow 21).u = 8268685686800731090025262899929508 := by decide
theorem row_log_021 : RowLogBounds 21 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_021, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_021).1
  · simpa only [row_u_021, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_022).2.1

private theorem row_l_022 : (witnessRow 22).l = 8268685686800731090025262899929501 := by decide
private theorem row_u_022 : (witnessRow 22).u = 9448262467252488276891188364335304 := by decide
theorem row_log_022 : RowLogBounds 22 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_022, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_022).1
  · simpa only [row_u_022, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_023).2.1

private theorem row_l_023 : (witnessRow 23).l = 9448262467252488276891188364335264 := by decide
private theorem row_u_023 : (witnessRow 23).u = 10735002905177808657823932600359271 := by decide
theorem row_log_023 : RowLogBounds 23 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_023, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_023).1
  · simpa only [row_u_023, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_024).2.1

theorem block_002_all_rows (i : ℕ)
    (hlo : 16 ≤ i) (hhi : i < 24) : RowLogBounds i := by
  interval_cases i <;> first
    | exact row_log_016
    | exact row_log_017
    | exact row_log_018
    | exact row_log_019
    | exact row_log_020
    | exact row_log_021
    | exact row_log_022
    | exact row_log_023

#print axioms block_002_all_rows
end GPT6RealPanelLog
