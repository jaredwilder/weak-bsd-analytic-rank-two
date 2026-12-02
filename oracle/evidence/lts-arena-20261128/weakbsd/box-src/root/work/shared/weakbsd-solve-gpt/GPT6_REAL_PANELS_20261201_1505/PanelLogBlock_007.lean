import PanelLogBase
import RealNodePair_007
import RealNodePair_008
/-! Original 617-cell real log certificate: block 007, rows 56-63.
Each row value and both true endpoint inequalities are checked by Lean.
Python only generated the proof obligations; it is not trusted. -/
namespace GPT6RealPanelLog
open GPT6WitnessBridge FearlessGridWitness
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
private theorem row_l_056 : (witnessRow 56).l = 136374296165777347023466925177973997 := by decide
private theorem row_u_056 : (witnessRow 56).u = 143811298684794120281278034937946636 := by decide
theorem row_log_056 : RowLogBounds 56 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_056, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_056).1
  · simpa only [row_u_056, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_057).2.1

private theorem row_l_057 : (witnessRow 57).l = 143811298684794120281277961594460217 := by decide
private theorem row_u_057 : (witnessRow 57).u = 151513880702767115367863363904761263 := by decide
theorem row_log_057 : RowLogBounds 57 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_057, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_057).1
  · simpa only [row_u_057, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_058).2.1

private theorem row_l_058 : (witnessRow 58).l = 151513880702767115367863287965244797 := by decide
private theorem row_u_058 : (witnessRow 58).u = 159486701509151704596008496730658359 := by decide
theorem row_log_058 : RowLogBounds 58 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_058, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_058).1
  · simpa only [row_u_058, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_059).2.1

private theorem row_l_059 : (witnessRow 59).l = 159486701509151704596008418149962095 := by decide
private theorem row_u_059 : (witnessRow 59).u = 167734420393403260278498947275273520 := by decide
theorem row_log_059 : RowLogBounds 59 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_059, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_059).1
  · simpa only [row_u_059, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_060).2.1

private theorem row_l_060 : (witnessRow 60).l = 167734420393403260278498866008239364 := by decide
private theorem row_u_060 : (witnessRow 60).u = 176261696644977154728120229398242461 := by decide
theorem row_log_060 : RowLogBounds 60 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_060, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_060).1
  · simpa only [row_u_060, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_061).2.1

private theorem row_l_061 : (witnessRow 61).l = 176261696644977154728120145399659955 := by decide
private theorem row_u_061 : (witnessRow 61).u = 185073189553328760257657856959201661 := by decide
theorem row_log_061 : RowLogBounds 61 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_061, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_061).1
  · simpa only [row_u_061, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_062).2.1

private theorem row_l_062 : (witnessRow 62).l = 185073189553328760257657770183555588 := by decide
private theorem row_u_062 : (witnessRow 62).u = 194173558407913449179897343817792018 := by decide
theorem row_log_062 : RowLogBounds 62 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_062, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_062).1
  · simpa only [row_u_062, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_063).2.1

private theorem row_l_063 : (witnessRow 63).l = 194173558407913449179897254217915522 := by decide
private theorem row_u_063 : (witnessRow 63).u = 203567462498186593807624203833678148 := by decide
theorem row_log_063 : RowLogBounds 63 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_063, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_063).1
  · simpa only [row_u_063, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_064).2.1

theorem block_007_all_rows (i : ℕ)
    (hlo : 56 ≤ i) (hhi : i < 64) : RowLogBounds i := by
  interval_cases i <;> first
    | exact row_log_056
    | exact row_log_057
    | exact row_log_058
    | exact row_log_059
    | exact row_log_060
    | exact row_log_061
    | exact row_log_062
    | exact row_log_063

#print axioms block_007_all_rows
end GPT6RealPanelLog
