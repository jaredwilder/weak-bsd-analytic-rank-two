import PanelLogBase
import RealNodePair_058
import RealNodePair_059
/-! Original 617-cell real log certificate: block 058, rows 464-471.
Each row value and both true endpoint inequalities are checked by Lean.
Python only generated the proof obligations; it is not trusted. -/
namespace GPT6RealPanelLog
open GPT6WitnessBridge FearlessGridWitness
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
private theorem row_l_464 : (witnessRow 464).l = 77575106919816763068345979255572372360 := by decide
private theorem row_u_464 : (witnessRow 464).u = 78077751842810570733699408535036021846 := by decide
theorem row_log_464 : RowLogBounds 464 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_464, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_464).1
  · simpa only [row_u_464, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_465).2.1

private theorem row_l_465 : (witnessRow 465).l = 78077751842810570733699345080730243664 := by decide
private theorem row_u_465 : (witnessRow 465).u = 78582563335401126524498038577555566031 := by decide
theorem row_log_465 : RowLogBounds 465 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_465, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_465).1
  · simpa only [row_u_465, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_466).2.1

private theorem row_l_466 : (witnessRow 466).l = 78582563335401126524497974850034578061 := by decide
private theorem row_u_466 : (witnessRow 466).u = 79089546056877885813054718078668137105 := by decide
theorem row_log_466 : RowLogBounds 466 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_466, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_466).1
  · simpa only [row_u_466, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_467).2.1

private theorem row_l_467 : (witnessRow 467).l = 79089546056877885813054654077345011393 := by decide
private theorem row_u_467 : (witnessRow 467).u = 79598704666530303971682232552233370910 := by decide
theorem row_log_467 : RowLogBounds 467 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_467, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_467).1
  · simpa only [row_u_467, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_468).2.1

private theorem row_l_468 : (witnessRow 468).l = 79598704666530303971682168276521178701 := by decide
private theorem row_u_468 : (witnessRow 468).u = 80110043823647836372693367512110903272 := by decide
theorem row_log_468 : RowLogBounds 468 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_468, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_468).1
  · simpa only [row_u_468, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_469).2.1

private theorem row_l_469 : (witnessRow 469).l = 80110043823647836372693302961422715819 := by decide
private theorem row_u_469 : (witnessRow 469).u = 80623568187519938388400908472160369239 := by decide
theorem row_log_469 : RowLogBounds 469 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_469, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_469).1
  · simpa only [row_u_469, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_470).2.1

private theorem row_l_470 : (witnessRow 470).l = 80623568187519938388400843645909258592 := by decide
private theorem row_u_470 : (witnessRow 470).u = 81139282417436065391117640946241404655 := by decide
theorem row_log_470 : RowLogBounds 470 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_470, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_470).1
  · simpa only [row_u_470, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_471).2.1

private theorem row_l_471 : (witnessRow 471).l = 81139282417436065391117575843840442058 := by decide
private theorem row_u_471 : (witnessRow 471).u = 81657191172685672753156350448213645083 := by decide
theorem row_log_471 : RowLogBounds 471 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_471, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_471).1
  · simpa only [row_u_471, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_472).2.1

theorem block_058_all_rows (i : ℕ)
    (hlo : 464 ≤ i) (hhi : i < 472) : RowLogBounds i := by
  interval_cases i <;> first
    | exact row_log_464
    | exact row_log_465
    | exact row_log_466
    | exact row_log_467
    | exact row_log_468
    | exact row_log_469
    | exact row_log_470
    | exact row_log_471

#print axioms block_058_all_rows
end GPT6RealPanelLog
