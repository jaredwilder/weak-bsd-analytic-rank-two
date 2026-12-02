import PanelLogBase
import RealNodePair_061
import RealNodePair_062
/-! Original 617-cell real log certificate: block 061, rows 488-495.
Each row value and both true endpoint inequalities are checked by Lean.
Python only generated the proof obligations; it is not trusted. -/
namespace GPT6RealPanelLog
open GPT6WitnessBridge FearlessGridWitness
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
private theorem row_l_488 : (witnessRow 488).l = 90245988682228303220797487351203197101 := by decide
private theorem row_u_488 : (witnessRow 488).u = 90801917239433748655166060185315210372 := by decide
theorem row_log_488 : RowLogBounds 488 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_488, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_488).1
  · simpa only [row_u_488, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_489).2.1

private theorem row_l_489 : (witnessRow 489).l = 90801917239433748655165988646406716898 := by decide
private theorem row_u_489 : (witnessRow 489).u = 91360124189182871150486679078054942654 := by decide
theorem row_log_489 : RowLogBounds 489 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_489, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_489).1
  · simpa only [row_u_489, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_490).2.1

private theorem row_l_490 : (witnessRow 490).l = 91360124189182871150486603465708288423 := by decide
private theorem row_u_490 : (witnessRow 490).u = 91920614190765126079072199744759649166 := by decide
theorem row_log_490 : RowLogBounds 490 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_490, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_490).1
  · simpa only [row_u_490, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_491).2.1

private theorem row_l_491 : (witnessRow 491).l = 91920614190765126079072123553902590251 := by decide
private theorem row_u_491 : (witnessRow 491).u = 92483391903469968813235407715187224530 := by decide
theorem row_log_491 : RowLogBounds 491 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_491, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_491).1
  · simpa only [row_u_491, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_492).2.1

private theorem row_l_492 : (witnessRow 492).l = 92483391903469968813235331213664403657 := by decide
private theorem row_u_492 : (witnessRow 492).u = 93048461986586854725289088504558570906 := by decide
theorem row_log_492 : RowLogBounds 492 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_492, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_492).1
  · simpa only [row_u_492, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_493).2.1

private theorem row_l_493 : (witnessRow 493).l = 93048461986586854725289011691737911826 := by decide
private theorem row_u_493 : (witnessRow 493).u = 93615829099405239187546027626733324156 := by decide
theorem row_log_493 : RowLogBounds 493 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_493, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_493).1
  · simpa only [row_u_493, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_494).2.1

private theorem row_l_494 : (witnessRow 494).l = 93615829099405239187545950501982749739 := by decide
private theorem row_u_494 : (witnessRow 494).u = 94185497901214577572319010595571120126 := by decide
theorem row_log_494 : RowLogBounds 494 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_494, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_494).1
  · simpa only [row_u_494, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_495).2.1

private theorem row_l_495 : (witnessRow 495).l = 94185497901214577572318933158258553271 := by decide
private theorem row_u_495 : (witnessRow 495).u = 94757473051304325251920822924931593834 := by decide
theorem row_log_495 : RowLogBounds 495 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_495, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_495).1
  · simpa only [row_u_495, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_496).2.1

theorem block_061_all_rows (i : ℕ)
    (hlo : 488 ≤ i) (hhi : i < 496) : RowLogBounds i := by
  interval_cases i <;> first
    | exact row_log_488
    | exact row_log_489
    | exact row_log_490
    | exact row_log_491
    | exact row_log_492
    | exact row_log_493
    | exact row_log_494
    | exact row_log_495

#print axioms block_061_all_rows
end GPT6RealPanelLog
