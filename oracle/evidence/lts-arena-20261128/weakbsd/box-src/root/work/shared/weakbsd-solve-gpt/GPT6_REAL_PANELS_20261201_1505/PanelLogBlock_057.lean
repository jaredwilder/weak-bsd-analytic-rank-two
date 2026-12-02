import PanelLogBase
import RealNodePair_057
import RealNodePair_058
/-! Original 617-cell real log certificate: block 057, rows 456-463.
Each row value and both true endpoint inequalities are checked by Lean.
Python only generated the proof obligations; it is not trusted. -/
namespace GPT6RealPanelLog
open GPT6WitnessBridge FearlessGridWitness
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
private theorem row_l_456 : (witnessRow 456).l = 73631384926614589584014292980425803910 := by decide
private theorem row_u_456 : (witnessRow 456).u = 74116865027254805649065887041072378735 := by decide
theorem row_log_456 : RowLogBounds 456 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_456, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_456).1
  · simpa only [row_u_456, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_457).2.1

private theorem row_l_457 : (witnessRow 457).l = 74116865027254805649065825751358851062 := by decide
private theorem row_u_457 : (witnessRow 457).u = 74604474423176126861060399913794586051 := by decide
theorem row_log_457 : RowLogBounds 457 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_457, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_457).1
  · simpa only [row_u_457, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_458).2.1

private theorem row_l_458 : (witnessRow 458).l = 74604474423176126861060338355561276981 := by decide
private theorem row_u_458 : (witnessRow 458).u = 75094217773668008592310678134232735936 := by decide
theorem row_log_458 : RowLogBounds 458 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_458, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_458).1
  · simpa only [row_u_458, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_459).2.1

private theorem row_l_459 : (witnessRow 459).l = 75094217773668008592310616306892716729 := by decide
private theorem row_u_459 : (witnessRow 459).u = 75586099738019906215129507216246464218 := by decide
theorem row_log_459 : RowLogBounds 459 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_459, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_459).1
  · simpa only [row_u_459, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_460).2.1

private theorem row_l_460 : (witnessRow 460).l = 75586099738019906215129445119212806143 := by decide
private theorem row_u_460 : (witnessRow 460).u = 76080124975521275101829672673695405967 := by decide
theorem row_log_460 : RowLogBounds 460 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_460, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_460).1
  · simpa only [row_u_460, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_461).2.1

private theorem row_l_461 : (witnessRow 461).l = 76080124975521275101829610306381181042 := by decide
private theorem row_u_461 : (witnessRow 461).u = 76576298145461570624723960020439197011 := by decide
theorem row_log_461 : RowLogBounds 461 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_461, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_461).1
  · simpa only [row_u_461, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_462).2.1

private theorem row_l_462 : (witnessRow 462).l = 76576298145461570624723897382257476497 := by decide
private theorem row_u_462 : (witnessRow 462).u = 77074623907130248156125154770337473163 := by decide
theorem row_log_462 : RowLogBounds 462 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_462, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_462).1
  · simpa only [row_u_462, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_463).2.1

private theorem row_l_463 : (witnessRow 463).l = 77074623907130248156125091860701328325 := by decide
private theorem row_u_463 : (witnessRow 463).u = 77575106919816763068346042437249869498 := by decide
theorem row_log_463 : RowLogBounds 463 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_463, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_463).1
  · simpa only [row_u_463, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_464).2.1

theorem block_057_all_rows (i : ℕ)
    (hlo : 456 ≤ i) (hhi : i < 464) : RowLogBounds i := by
  interval_cases i <;> first
    | exact row_log_456
    | exact row_log_457
    | exact row_log_458
    | exact row_log_459
    | exact row_log_460
    | exact row_log_461
    | exact row_log_462
    | exact row_log_463

#print axioms block_057_all_rows
end GPT6RealPanelLog
