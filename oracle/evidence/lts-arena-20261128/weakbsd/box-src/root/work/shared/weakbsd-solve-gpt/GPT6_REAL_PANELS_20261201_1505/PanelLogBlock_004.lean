import PanelLogBase
import RealNodePair_004
import RealNodePair_005
/-! Original 617-cell real log certificate: block 004, rows 32-39.
Each row value and both true endpoint inequalities are checked by Lean.
Python only generated the proof obligations; it is not trusted. -/
namespace GPT6RealPanelLog
open GPT6WitnessBridge FearlessGridWitness
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
private theorem row_l_032 : (witnessRow 32).l = 25445932812273324225953025044417224 := by decide
private theorem row_u_032 : (witnessRow 32).u = 27906814192952467428835262294420363 := by decide
theorem row_log_032 : RowLogBounds 32 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_032, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_032).1
  · simpa only [row_u_032, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_033).2.1

private theorem row_l_033 : (witnessRow 33).l = 27906814192952467428835260630501743 := by decide
private theorem row_u_033 : (witnessRow 33).u = 30521452125658896953639456551128282 := by decide
theorem row_log_033 : RowLogBounds 33 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_033, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_033).1
  · simpa only [row_u_033, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_034).2.1

private theorem row_l_034 : (witnessRow 34).l = 30521452125658896953639449620192206 := by decide
private theorem row_u_034 : (witnessRow 34).u = 33294505899847985113151122112981755 := by decide
theorem row_log_034 : RowLogBounds 34 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_034, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_034).1
  · simpa only [row_u_034, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_035).2.1

private theorem row_l_035 : (witnessRow 35).l = 33294505899847985113151094559727056 := by decide
private theorem row_u_035 : (witnessRow 35).u = 36230634804975104220155772668290105 := by decide
theorem row_log_035 : RowLogBounds 35 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_035, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_035).1
  · simpa only [row_u_035, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_036).2.1

private theorem row_l_036 : (witnessRow 36).l = 36230634804975104220155743412162567 := by decide
private theorem row_u_036 : (witnessRow 36).u = 39334498130495626587438922170190210 := by decide
theorem row_log_036 : RowLogBounds 36 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_036, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_036).1
  · simpa only [row_u_036, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_037).2.1

private theorem row_l_037 : (witnessRow 37).l = 39334498130495626587438891266148082 := by decide
private theorem row_u_037 : (witnessRow 37).u = 42610755165864924527786084478825758 := by decide
theorem row_log_037 : RowLogBounds 37 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_037, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_037).1
  · simpa only [row_u_037, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_038).2.1

private theorem row_l_038 : (witnessRow 38).l = 42610755165864924527786051881720693 := by decide
private theorem row_u_038 : (witnessRow 38).u = 46064065200538370353982773453832321 := by decide
theorem row_log_038 : RowLogBounds 38 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_038, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_038).1
  · simpa only [row_u_038, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_039).2.1

private theorem row_l_039 : (witnessRow 39).l = 46064065200538370353982739118515975 := by decide
private theorem row_u_039 : (witnessRow 39).u = 49699087523971336378814502954845470 := by decide
theorem row_log_039 : RowLogBounds 39 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_039, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_039).1
  · simpa only [row_u_039, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_040).2.1

theorem block_004_all_rows (i : ℕ)
    (hlo : 32 ≤ i) (hhi : i < 40) : RowLogBounds i := by
  interval_cases i <;> first
    | exact row_log_032
    | exact row_log_033
    | exact row_log_034
    | exact row_log_035
    | exact row_log_036
    | exact row_log_037
    | exact row_log_038
    | exact row_log_039

#print axioms block_004_all_rows
end GPT6RealPanelLog
