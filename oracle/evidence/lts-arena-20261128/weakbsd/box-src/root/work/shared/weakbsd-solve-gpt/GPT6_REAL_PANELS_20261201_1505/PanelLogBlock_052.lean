import PanelLogBase
import RealNodePair_052
import RealNodePair_053
/-! Original 617-cell real log certificate: block 052, rows 416-423.
Each row value and both true endpoint inequalities are checked by Lean.
Python only generated the proof obligations; it is not trusted. -/
namespace GPT6RealPanelLog
open GPT6WitnessBridge FearlessGridWitness
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
private theorem row_l_416 : (witnessRow 416).l = 55904714388564493324418754076499711718 := by decide
private theorem row_u_416 : (witnessRow 416).u = 56308843295313908808235258112763488740 := by decide
theorem row_log_416 : RowLogBounds 416 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_416, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_416).1
  · simpa only [row_u_416, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_417).2.1

private theorem row_l_417 : (witnessRow 417).l = 56308843295313908808235214871588997765 := by decide
private theorem row_u_417 : (witnessRow 417).u = 56714915125766214546483278442415514881 := by decide
theorem row_log_417 : RowLogBounds 417 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_417, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_417).1
  · simpa only [row_u_417, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_418).2.1

private theorem row_l_418 : (witnessRow 418).l = 56714915125766214546483234799855756701 := by decide
private theorem row_u_418 : (witnessRow 418).u = 57122934539210865911475643568061466761 := by decide
theorem row_log_418 : RowLogBounds 418 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_418, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_418).1
  · simpa only [row_u_418, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_419).2.1

private theorem row_l_419 : (witnessRow 419).l = 57122934539210865911475598963420643865 := by decide
private theorem row_u_419 : (witnessRow 419).u = 57532906194937318275525139011250103235 := by decide
theorem row_log_419 : RowLogBounds 419 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_419, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_419).1
  · simpa only [row_u_419, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_420).2.1

private theorem row_l_420 : (witnessRow 420).l = 57532906194937318275525091395906324039 := by decide
private theorem row_u_420 : (witnessRow 420).u = 57944834752235027010944550262574441861 := by decide
theorem row_log_420 : RowLogBounds 420 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_420, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_420).1
  · simpa only [row_u_420, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_421).2.1

private theorem row_l_421 : (witnessRow 421).l = 57944834752235027010944502249747587435 := by decide
private theorem row_u_421 : (witnessRow 421).u = 58358724870393447490046662847947591730 := by decide
theorem row_log_421 : RowLogBounds 421 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_421, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_421).1
  · simpa only [row_u_421, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_422).2.1

private theorem row_l_422 : (witnessRow 422).l = 58358724870393447490046614606760408710 := by decide
private theorem row_u_422 : (witnessRow 422).u = 58774581208702035085144262282089584306 := by decide
theorem row_log_422 : RowLogBounds 422 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_422, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_422).1
  · simpa only [row_u_422, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_423).2.1

private theorem row_l_423 : (witnessRow 423).l = 58774581208702035085144213812000292341 := by decide
private theorem row_u_423 : (witnessRow 423).u = 59192408426450245168550134078860055368 := by decide
theorem row_log_423 : RowLogBounds 423 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_423, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_423).1
  · simpa only [row_u_423, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_424).2.1

theorem block_052_all_rows (i : ℕ)
    (hlo : 416 ≤ i) (hhi : i < 424) : RowLogBounds i := by
  interval_cases i <;> first
    | exact row_log_416
    | exact row_log_417
    | exact row_log_418
    | exact row_log_419
    | exact row_log_420
    | exact row_log_421
    | exact row_log_422
    | exact row_log_423

#print axioms block_052_all_rows
end GPT6RealPanelLog
