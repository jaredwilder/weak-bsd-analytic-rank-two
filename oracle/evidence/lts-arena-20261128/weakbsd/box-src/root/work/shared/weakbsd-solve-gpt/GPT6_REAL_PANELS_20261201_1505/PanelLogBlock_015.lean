import PanelLogBase
import RealNodePair_015
import RealNodePair_016
/-! Original 617-cell real log certificate: block 015, rows 120-127.
Each row value and both true endpoint inequalities are checked by Lean.
Python only generated the proof obligations; it is not trusted. -/
namespace GPT6RealPanelLog
open GPT6WitnessBridge FearlessGridWitness
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
private theorem row_l_120 : (witnessRow 120).l = 1341875363147226082227990604576576538 := by decide
private theorem row_u_120 : (witnessRow 120).u = 1375702581141471635102953119790951556 := by decide
theorem row_log_120 : RowLogBounds 120 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_120, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_120).1
  · simpa only [row_u_120, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_121).2.1

private theorem row_l_121 : (witnessRow 121).l = 1375702581141471635102952128265573699 := by decide
private theorem row_u_121 : (witnessRow 121).u = 1410093573159817237824961836817637470 := by decide
theorem row_log_121 : RowLogBounds 121 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_121, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_121).1
  · simpa only [row_u_121, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_122).2.1

private theorem row_l_122 : (witnessRow 122).l = 1410093573159817237824960828835687875 := by decide
private theorem row_u_122 : (witnessRow 122).u = 1445052998491718262706803244720521027 := by decide
theorem row_log_122 : RowLogBounds 122 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_122, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_122).1
  · simpa only [row_u_122, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_123).2.1

private theorem row_l_123 : (witnessRow 123).l = 1445052998491718262706802220146554658 := by decide
private theorem row_u_123 : (witnessRow 123).u = 1480585516426630082061262857359237761 := by decide
theorem row_log_123 : RowLogBounds 123 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_123, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_123).1
  · simpa only [row_u_123, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_124).2.1

private theorem row_l_124 : (witnessRow 124).l = 1480585516426630082061261816057809585 := by decide
private theorem row_u_124 : (witnessRow 124).u = 1516695786254008068201126188593423265 := by decide
theorem row_log_124 : RowLogBounds 124 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_124, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_124).1
  · simpa only [row_u_124, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_125).2.1

private theorem row_l_125 : (witnessRow 125).l = 1516695786254008068201125130429088247 := by decide
private theorem row_u_125 : (witnessRow 125).u = 1553388467263307593439178752282713110 := by decide
theorem row_log_125 : RowLogBounds 125 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_125, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_125).1
  · simpa only [row_u_125, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_126).2.1

private theorem row_l_126 : (witnessRow 126).l = 1553388467263307593439177677120026212 := by decide
private theorem row_u_126 : (witnessRow 126).u = 1590668218743984030088206062286742887 := by decide
theorem row_log_126 : RowLogBounds 126 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_126, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_126).1
  · simpa only [row_u_126, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_127).2.1

private theorem row_l_127 : (witnessRow 127).l = 1590668218743984030088204969990258945 := by decide
private theorem row_u_127 : (witnessRow 127).u = 1628539699985492750460993632465148133 := by decide
theorem row_log_127 : RowLogBounds 127 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_127, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_127).1
  · simpa only [row_u_127, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_128).2.1

theorem block_015_all_rows (i : ℕ)
    (hlo : 120 ≤ i) (hhi : i < 128) : RowLogBounds i := by
  interval_cases i <;> first
    | exact row_log_120
    | exact row_log_121
    | exact row_log_122
    | exact row_log_123
    | exact row_log_124
    | exact row_log_125
    | exact row_log_126
    | exact row_log_127

#print axioms block_015_all_rows
end GPT6RealPanelLog
