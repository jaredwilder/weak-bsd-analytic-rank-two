import PanelLogBase
import RealNodePair_018
import RealNodePair_019
/-! Original 617-cell real log certificate: block 018, rows 144-151.
Each row value and both true endpoint inequalities are checked by Lean.
Python only generated the proof obligations; it is not trusted. -/
namespace GPT6RealPanelLog
open GPT6WitnessBridge FearlessGridWitness
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
private theorem row_l_144 : (witnessRow 144).l = 2318760627518406670089967578378404586 := by decide
private theorem row_u_144 : (witnessRow 144).u = 2367404385980736177622865064469280339 := by decide
theorem row_log_144 : RowLogBounds 144 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_144, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_144).1
  · simpa only [row_u_144, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_145).2.1

private theorem row_l_145 : (witnessRow 145).l = 2367404385980736177622863165981374746 := by decide
private theorem row_u_145 : (witnessRow 145).u = 2416723741414094670509660187816028935 := by decide
theorem row_log_145 : RowLogBounds 145 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_145, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_145).1
  · simpa only [row_u_145, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_146).2.1

private theorem row_l_146 : (witnessRow 146).l = 2416723741414094670509658263051786577 := by decide
private theorem row_u_146 : (witnessRow 146).u = 2466723353107937521063140334670448153 := by decide
theorem row_log_146 : RowLogBounds 146 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_146, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_146).1
  · simpa only [row_u_146, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_147).2.1

private theorem row_l_147 : (witnessRow 147).l = 2466723353107937521063138383449275648 := by decide
private theorem row_u_147 : (witnessRow 147).u = 2517407880351720101596091018892173591 := by decide
theorem row_log_147 : RowLogBounds 147 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_147, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_147).1
  · simpa only [row_u_147, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_148).2.1

private theorem row_l_148 : (witnessRow 148).l = 2517407880351720101596089041033477558 := by decide
private theorem row_u_148 : (witnessRow 148).u = 2568781982434897784421297754340840768 := by decide
theorem row_log_148 : RowLogBounds 148 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_148, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_148).1
  · simpa only [row_u_148, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_149).2.1

private theorem row_l_149 : (witnessRow 149).l = 2568781982434897784421295749664027831 := by decide
private theorem row_u_149 : (witnessRow 149).u = 2620850318646925941851546054876085286 := by decide
theorem row_log_149 : RowLogBounds 149 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_149, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_149).1
  · simpa only [row_u_149, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_150).2.1

private theorem row_l_150 : (witnessRow 150).l = 2620850318646925941851544023200562062 := by decide
private theorem row_u_150 : (witnessRow 150).u = 2673617548277259946199621434357542715 := by decide
theorem row_log_150 : RowLogBounds 150 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_150, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_150).1
  · simpa only [row_u_150, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_151).2.1

private theorem row_l_151 : (witnessRow 151).l = 2673617548277259946199619375502715851 := by decide
private theorem row_u_151 : (witnessRow 151).u = 2727088330615355169778309406644848657 := by decide
theorem row_log_151 : RowLogBounds 151 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_151, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_151).1
  · simpa only [row_u_151, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_152).2.1

theorem block_018_all_rows (i : ℕ)
    (hlo : 144 ≤ i) (hhi : i < 152) : RowLogBounds i := by
  interval_cases i <;> first
    | exact row_log_144
    | exact row_log_145
    | exact row_log_146
    | exact row_log_147
    | exact row_log_148
    | exact row_log_149
    | exact row_log_150
    | exact row_log_151

#print axioms block_018_all_rows
end GPT6RealPanelLog
