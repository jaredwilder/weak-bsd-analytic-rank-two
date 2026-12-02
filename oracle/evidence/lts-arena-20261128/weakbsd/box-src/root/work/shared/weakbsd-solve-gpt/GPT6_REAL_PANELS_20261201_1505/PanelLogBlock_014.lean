import PanelLogBase
import RealNodePair_014
import RealNodePair_015
/-! Original 617-cell real log certificate: block 014, rows 112-119.
Each row value and both true endpoint inequalities are checked by Lean.
Python only generated the proof obligations; it is not trusted. -/
namespace GPT6RealPanelLog
open GPT6WitnessBridge FearlessGridWitness
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
private theorem row_l_112 : (witnessRow 112).l = 1090994369326218776187735119628543090 := by decide
private theorem row_u_112 : (witnessRow 112).u = 1120479129548057333546598591964309943 := by decide
theorem row_log_112 : RowLogBounds 112 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_112, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_112).1
  · simpa only [row_u_112, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_113).2.1

private theorem row_l_113 : (witnessRow 113).l = 1120479129548057333546597727215484736 := by decide
private theorem row_u_113 : (witnessRow 113).u = 1150490389478352962250224280928295482 := by decide
theorem row_log_113 : RowLogBounds 113 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_113, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_113).1
  · simpa only [row_u_113, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_114).2.1

private theorem row_l_114 : (witnessRow 114).l = 1150490389478352962250223400806458816 := by decide
private theorem row_u_114 : (witnessRow 114).u = 1181032808406561034611398549891394081 := by decide
theorem row_log_114 : RowLogBounds 114 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_114, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_114).1
  · simpa only [row_u_114, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_115).2.1

private theorem row_l_115 : (witnessRow 115).l = 1181032808406561034611397654261100920 := by decide
private theorem row_u_115 : (witnessRow 115).u = 1212111045622136922942906912713241279 := by decide
theorem row_log_115 : RowLogBounds 115 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_115, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_115).1
  · simpa only [row_u_115, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_116).2.1

private theorem row_l_116 : (witnessRow 116).l = 1212111045622136922942906001439046590 := by decide
private theorem row_u_116 : (witnessRow 116).u = 1243729760414535999557534883253472663 := by decide
theorem row_log_116 : RowLogBounds 116 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_116, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_116).1
  · simpa only [row_u_116, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_117).2.1

private theorem row_l_117 : (witnessRow 117).l = 1243729760414535999557533956199931411 := by decide
private theorem row_u_117 : (witnessRow 117).u = 1275893612073213636768067975371723810 := by decide
theorem row_log_117 : RowLogBounds 117 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_117, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_117).1
  · simpa only [row_u_117, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_118).2.1

private theorem row_l_118 : (witnessRow 118).l = 1275893612073213636768067032403390958 := by decide
private theorem row_u_118 : (witnessRow 118).u = 1308607259887625206887291702927630289 := by decide
theorem row_log_118 : RowLogBounds 118 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_118, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_118).1
  · simpa only [row_u_118, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_119).2.1

private theorem row_l_119 : (witnessRow 119).l = 1308607259887625206887290743909060821 := by decide
private theorem row_u_119 : (witnessRow 119).u = 1341875363147226082227991579780827692 := by decide
theorem row_log_119 : RowLogBounds 119 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_119, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_119).1
  · simpa only [row_u_119, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_120).2.1

theorem block_014_all_rows (i : ℕ)
    (hlo : 112 ≤ i) (hhi : i < 120) : RowLogBounds i := by
  interval_cases i <;> first
    | exact row_log_112
    | exact row_log_113
    | exact row_log_114
    | exact row_log_115
    | exact row_log_116
    | exact row_log_117
    | exact row_log_118
    | exact row_log_119

#print axioms block_014_all_rows
end GPT6RealPanelLog
