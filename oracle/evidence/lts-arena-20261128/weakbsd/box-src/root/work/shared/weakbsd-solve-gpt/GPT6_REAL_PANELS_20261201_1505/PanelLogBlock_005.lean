import PanelLogBase
import RealNodePair_005
import RealNodePair_006
/-! Original 617-cell real log certificate: block 005, rows 40-47.
Each row value and both true endpoint inequalities are checked by Lean.
Python only generated the proof obligations; it is not trusted. -/
namespace GPT6RealPanelLog
open GPT6WitnessBridge FearlessGridWitness
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
private theorem row_l_040 : (witnessRow 40).l = 49699087523971336378814466836169498 := by decide
private theorem row_u_040 : (witnessRow 40).u = 53520481425619194915066786841500778 := by decide
theorem row_log_040 : RowLogBounds 40 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_040, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_040).1
  · simpa only [row_u_040, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_041).2.1

private theorem row_l_041 : (witnessRow 41).l = 53520481425619194915066748894316835 := by decide
private theorem row_u_041 : (witnessRow 41).u = 57532906194937318275525138973433817 := by decide
theorem row_log_041 : RowLogBounds 41 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_041, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_041).1
  · simpa only [row_u_041, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_042).2.1

private theorem row_l_042 : (witnessRow 42).l = 57532906194937318275525099152593559 := by decide
private theorem row_u_042 : (witnessRow 42).u = 61741021121381078772975073210280162 := by decide
theorem row_log_042 : RowLogBounds 42 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_042, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_042).1
  · simpa only [row_u_042, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_043).2.1

private theorem row_l_043 : (witnessRow 43).l = 61741021121381078772975031470635243 := by decide
private theorem row_u_043 : (witnessRow 43).u = 66149485494405848720202103411675384 := by decide
theorem row_log_043 : RowLogBounds 43 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_043, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_043).1
  · simpa only [row_u_043, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_044).2.1

private theorem row_l_044 : (witnessRow 44).l = 66149485494405848720202059708077459 := by decide
private theorem row_u_044 : (witnessRow 44).u = 70762958603467000429991743437255056 := by decide
theorem row_log_044 : RowLogBounds 44 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_044, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_044).1
  · simpa only [row_u_044, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_045).2.1

private theorem row_l_045 : (witnessRow 45).l = 70762958603467000429991697724555780 := by decide
private theorem row_u_045 : (witnessRow 45).u = 75586099738019906215129507146654750 := by decide
theorem row_log_045 : RowLogBounds 45 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_045, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_045).1
  · simpa only [row_u_045, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_046).2.1

private theorem row_l_046 : (witnessRow 46).l = 75586099738019906215129459379705778 := by decide
private theorem row_u_046 : (witnessRow 46).u = 80623568187519938388400908399510042 := by decide
theorem row_log_046 : RowLogBounds 46 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_046, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_046).1
  · simpa only [row_u_046, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_047).2.1

private theorem row_l_047 : (witnessRow 47).l = 80623568187519938388400858533163029 := by decide
private theorem row_u_047 : (witnessRow 47).u = 85880023241422469262591461055456499 := by decide
theorem row_log_047 : RowLogBounds 47 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_047, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_047).1
  · simpa only [row_u_047, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_048).2.1

theorem block_005_all_rows (i : ℕ)
    (hlo : 40 ≤ i) (hhi : i < 48) : RowLogBounds i := by
  interval_cases i <;> first
    | exact row_log_040
    | exact row_log_041
    | exact row_log_042
    | exact row_log_043
    | exact row_log_044
    | exact row_log_045
    | exact row_log_046
    | exact row_log_047

#print axioms block_005_all_rows
end GPT6RealPanelLog
