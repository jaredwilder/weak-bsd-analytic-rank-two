import PanelLogBase
import RealNodePair_051
import RealNodePair_052
/-! Original 617-cell real log certificate: block 051, rows 408-415.
Each row value and both true endpoint inequalities are checked by Lean.
Python only generated the proof obligations; it is not trusted. -/
namespace GPT6RealPanelLog
open GPT6WitnessBridge FearlessGridWitness
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
private theorem row_l_408 : (witnessRow 408).l = 52741069273138573935888939730647381871 := by decide
private theorem row_u_408 : (witnessRow 408).u = 53129822524685260787513246378820384102 := by decide
theorem row_log_408 : RowLogBounds 408 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_408, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_408).1
  · simpa only [row_u_408, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_409).2.1

private theorem row_l_409 : (witnessRow 409).l = 53129822524685260787513204840288686688 := by decide
private theorem row_u_409 : (witnessRow 409).u = 53520481425619194915066786859929212452 := by decide
theorem row_log_409 : RowLogBounds 409 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_409, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_409).1
  · simpa only [row_u_409, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_410).2.1

private theorem row_l_410 : (witnessRow 410).l = 53520481425619194915066745118026294027 := by decide
private theorem row_u_410 : (witnessRow 410).u = 53913050635229831690862388023491044343 := by decide
theorem row_log_410 : RowLogBounds 410 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_410, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_410).1
  · simpa only [row_u_410, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_411).2.1

private theorem row_l_411 : (witnessRow 411).l = 53913050635229831690862346077717617837 := by decide
private theorem row_u_411 : (witnessRow 411).u = 54307534812806626487212835383365553401 := by decide
theorem row_log_411 : RowLogBounds 411 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_411, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_411).1
  · simpa only [row_u_411, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_412).2.1

private theorem row_l_412 : (witnessRow 412).l = 54307534812806626487212793233209712575 := by decide
private theorem row_u_412 : (witnessRow 412).u = 54703938617639034676430914453412589347 := by decide
theorem row_log_412 : RowLogBounds 412 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_412, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_412).1
  · simpa only [row_u_412, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_413).2.1

private theorem row_l_413 : (witnessRow 413).l = 54703938617639034676430872098295824301 := by decide
private theorem row_u_413 : (witnessRow 413).u = 55102266709016511630829410747492928755 := by decide
theorem row_log_413 : RowLogBounds 413 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_413, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_413).1
  · simpa only [row_u_413, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_414).2.1

private theorem row_l_414 : (witnessRow 414).l = 55102266709016511630829368186507641114 := by decide
private theorem row_u_414 : (witnessRow 414).u = 55502523746228512722721109779471900170 := by decide
theorem row_log_414 : RowLogBounds 414 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_414, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_414).1
  · simpa only [row_u_414, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_415).2.1

private theorem row_l_415 : (witnessRow 415).l = 55502523746228512722721067010181632601 := by decide
private theorem row_u_415 : (witnessRow 415).u = 55904714388564493324418797063235901811 := by decide
theorem row_log_415 : RowLogBounds 415 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_415, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_415).1
  · simpa only [row_u_415, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_416).2.1

theorem block_051_all_rows (i : ℕ)
    (hlo : 408 ≤ i) (hhi : i < 416) : RowLogBounds i := by
  interval_cases i <;> first
    | exact row_log_408
    | exact row_log_409
    | exact row_log_410
    | exact row_log_411
    | exact row_log_412
    | exact row_log_413
    | exact row_log_414
    | exact row_log_415

#print axioms block_051_all_rows
end GPT6RealPanelLog
