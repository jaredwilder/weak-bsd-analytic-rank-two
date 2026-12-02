import PanelLogBase
import RealNodePair_073
import RealNodePair_074
/-! Original 617-cell real log certificate: block 073, rows 584-591.
Each row value and both true endpoint inequalities are checked by Lean.
Python only generated the proof obligations; it is not trusted. -/
namespace GPT6RealPanelLog
open GPT6WitnessBridge FearlessGridWitness
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
private theorem row_l_584 : (witnessRow 584).l = 154670319450502058912618128835314192942 := by decide
private theorem row_u_584 : (witnessRow 584).u = 155466220051816999944691860444201467055 := by decide
theorem row_log_584 : RowLogBounds 584 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_584, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_584).1
  · simpa only [row_u_584, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_585).2.1

private theorem row_l_585 : (witnessRow 585).l = 155466220051816999944691736837061474774 := by decide
private theorem row_u_585 : (witnessRow 585).u = 156264846337463333779744994476067396970 := by decide
theorem row_log_585 : RowLogBounds 585 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_585, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_585).1
  · simpa only [row_u_585, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_586).2.1

private theorem row_l_586 : (witnessRow 586).l = 156264846337463333779744870445971452711 := by decide
private theorem row_u_586 : (witnessRow 586).u = 157066202966730515790090439629683369014 := by decide
theorem row_log_586 : RowLogBounds 586 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_586, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_586).1
  · simpa only [row_u_586, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_587).2.1

private theorem row_l_587 : (witnessRow 587).l = 157066202966730515790090315175878841643 := by decide
private theorem row_u_587 : (witnessRow 587).u = 157870294598908001348040981418909443066 := by decide
theorem row_log_587 : RowLogBounds 587 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_587, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_587).1
  · simpa only [row_u_587, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_588).2.1

private theorem row_l_588 : (witnessRow 588).l = 157870294598908001348040856540511851941 := by decide
private theorem row_u_588 : (witnessRow 588).u = 158677125893285245825909405357607509530 := by decide
theorem row_log_588 : RowLogBounds 588 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_588, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_588).1
  · simpa only [row_u_588, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_589).2.1

private theorem row_l_589 : (witnessRow 589).l = 158677125893285245825909280053081316092 := by decide
private theorem row_u_589 : (witnessRow 589).u = 159486701509151704596008496959648450065 := by decide
theorem row_log_589 : RowLogBounds 589 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_589, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_589).1
  · simpa only [row_u_589, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_590).2.1

private theorem row_l_590 : (witnessRow 590).l = 159486701509151704596008371224435533813 := by decide
private theorem row_u_590 : (witnessRow 590).u = 160299026105796833030651041738944725277 := by decide
theorem row_log_590 : RowLogBounds 590 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_590, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_590).1
  · simpa only [row_u_590, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_591).2.1

private theorem row_l_591 : (witnessRow 591).l = 160299026105796833030650915555241759191 := by decide
private theorem row_u_591 : (witnessRow 591).u = 161114104342510086502149825209590533574 := by decide
theorem row_log_591 : RowLogBounds 591 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_591, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_591).1
  · simpa only [row_u_591, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_592).2.1

theorem block_073_all_rows (i : ℕ)
    (hlo : 584 ≤ i) (hhi : i < 592) : RowLogBounds i := by
  interval_cases i <;> first
    | exact row_log_584
    | exact row_log_585
    | exact row_log_586
    | exact row_log_587
    | exact row_log_588
    | exact row_log_589
    | exact row_log_590
    | exact row_log_591

#print axioms block_073_all_rows
end GPT6RealPanelLog
