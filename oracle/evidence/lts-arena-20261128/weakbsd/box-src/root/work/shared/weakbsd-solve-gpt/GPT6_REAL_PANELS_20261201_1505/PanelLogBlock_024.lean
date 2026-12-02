import PanelLogBase
import RealNodePair_024
import RealNodePair_025
/-! Original 617-cell real log certificate: block 024, rows 192-199.
Each row value and both true endpoint inequalities are checked by Lean.
Python only generated the proof obligations; it is not trusted. -/
namespace GPT6RealPanelLog
open GPT6WitnessBridge FearlessGridWitness
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
private theorem row_l_192 : (witnessRow 192).l = 5496321487451038032805849350719062523 := by decide
private theorem row_u_192 : (witnessRow 192).u = 5582649579028418806147985222106062547 := by decide
theorem row_log_192 : RowLogBounds 192 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_192, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_192).1
  · simpa only [row_u_192, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_193).2.1

private theorem row_l_193 : (witnessRow 193).l = 5582649579028418806147981017779308972 := by decide
private theorem row_u_193 : (witnessRow 193).u = 5669876913470686435857721107532352811 := by decide
theorem row_log_193 : RowLogBounds 193 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_193, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_193).1
  · simpa only [row_u_193, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_194).2.1

private theorem row_l_194 : (witnessRow 194).l = 5669876913470686435857716859524575484 := by decide
private theorem row_u_194 : (witnessRow 194).u = 5758008150067296294247846681729040432 := by decide
theorem row_log_194 : RowLogBounds 194 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_194, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_194).1
  · simpa only [row_u_194, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_195).2.1

private theorem row_l_195 : (witnessRow 195).l = 5758008150067296294247842389814497681 := by decide
private theorem row_u_195 : (witnessRow 195).u = 5847047948107703753631147458555761039 := by decide
theorem row_log_195 : RowLogBounds 195 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_195, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_195).1
  · simpa only [row_u_195, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_196).2.1

private theorem row_l_196 : (witnessRow 196).l = 5847047948107703753631143122508710995 := by decide
private theorem row_u_196 : (witnessRow 196).u = 5937000966881364186320408951872150102 := by decide
theorem row_log_196 : RowLogBounds 196 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_196, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_196).1
  · simpa only [row_u_196, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_197).2.1

private theorem row_l_197 : (witnessRow 197).l = 5937000966881364186320404571466850864 := by decide
private theorem row_u_197 : (witnessRow 197).u = 6027871865677732964628416675537843247 := by decide
theorem row_log_197 : RowLogBounds 197 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_197, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_197).1
  · simpa only [row_u_197, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_198).2.1

private theorem row_l_198 : (witnessRow 198).l = 6027871865677732964628412250548551007 := by decide
private theorem row_u_198 : (witnessRow 198).u = 6119665303786265460867956143412476140 := by decide
theorem row_log_198 : RowLogBounds 198 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_198, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_198).1
  · simpa only [row_u_198, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_199).2.1

private theorem row_l_199 : (witnessRow 199).l = 6119665303786265460867951673613433512 := by decide
private theorem row_u_199 : (witnessRow 199).u = 6212385940496417047351812869355684444 := by decide
theorem row_log_199 : RowLogBounds 199 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_199, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_199).1
  · simpa only [row_u_199, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_200).2.1

theorem block_024_all_rows (i : ℕ)
    (hlo : 192 ≤ i) (hhi : i < 200) : RowLogBounds i := by
  interval_cases i <;> first
    | exact row_log_192
    | exact row_log_193
    | exact row_log_194
    | exact row_log_195
    | exact row_log_196
    | exact row_log_197
    | exact row_log_198
    | exact row_log_199

#print axioms block_024_all_rows
end GPT6RealPanelLog
