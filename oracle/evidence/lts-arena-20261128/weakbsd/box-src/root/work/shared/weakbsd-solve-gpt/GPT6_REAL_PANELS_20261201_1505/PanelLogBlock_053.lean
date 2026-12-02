import PanelLogBase
import RealNodePair_053
import RealNodePair_054
/-! Original 617-cell real log certificate: block 053, rows 424-431.
Each row value and both true endpoint inequalities are checked by Lean.
Python only generated the proof obligations; it is not trusted. -/
namespace GPT6RealPanelLog
open GPT6WitnessBridge FearlessGridWitness
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
private theorem row_l_424 : (witnessRow 424).l = 59192408426450245168550085379326874097 := by decide
private theorem row_u_424 : (witnessRow 424).u = 59612211182927533112577063752118640062 := by decide
theorem row_log_424 : RowLogBounds 424 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_424, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_424).1
  · simpa only [row_u_424, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_425).2.1

private theorem row_l_425 : (witnessRow 425).l = 59612211182927533112577014822599789789 := by decide
private theorem row_u_425 : (witnessRow 425).u = 60033994137423354289537836815724974182 := by decide
theorem row_log_425 : RowLogBounds 425 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_425, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_425).1
  · simpa only [row_u_425, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_426).2.1

private theorem row_l_426 : (witnessRow 426).l = 60033994137423354289537787655678674537 := by decide
private theorem row_u_426 : (witnessRow 426).u = 60457761949227164071745238783538693507 := by decide
theorem row_log_426 : RowLogBounds 426 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_426, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_426).1
  · simpa only [row_u_426, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_427).2.1

private theorem row_l_427 : (witnessRow 427).l = 60457761949227164071745189392423164144 := by decide
private theorem row_u_427 : (witnessRow 427).u = 60883519277628417831512055169419433188 := by decide
theorem row_log_427 : RowLogBounds 427 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_427, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_427).1
  · simpa only [row_u_427, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_428).2.1

private theorem row_l_428 : (witnessRow 428).l = 60883519277628417831512005546692894182 := by decide
private theorem row_u_428 : (witnessRow 428).u = 61311270781916570941151071487226829004 := by decide
theorem row_log_428 : RowLogBounds 428 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_428, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_428).1
  · simpa only [row_u_428, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_429).2.1

private theorem row_l_429 : (witnessRow 429).l = 61311270781916570941151021632347500424 := by decide
private theorem row_u_429 : (witnessRow 429).u = 61741021121381078772975073250820516745 := by decide
theorem row_log_429 : RowLogBounds 429 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_429, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_429).1
  · simpa only [row_u_429, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_430).2.1

private theorem row_l_430 : (witnessRow 430).l = 61741021121381078772975023163246618035 := by decide
private theorem row_u_430 : (witnessRow 430).u = 62172774955311396699296845974060131559 := by decide
theorem row_log_430 : RowLogBounds 430 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_430, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_430).1
  · simpa only [row_u_430, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_431).2.1

private theorem row_l_431 : (witnessRow 431).l = 62172774955311396699296795653249882779 := by decide
private theorem row_u_431 : (witnessRow 431).u = 62606536942996980092429175170805309225 := by decide
theorem row_log_431 : RowLogBounds 431 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_431, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_431).1
  · simpa only [row_u_431, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_432).2.1

theorem block_053_all_rows (i : ℕ)
    (hlo : 424 ≤ i) (hhi : i < 432) : RowLogBounds i := by
  interval_cases i <;> first
    | exact row_log_424
    | exact row_log_425
    | exact row_log_426
    | exact row_log_427
    | exact row_log_428
    | exact row_log_429
    | exact row_log_430
    | exact row_log_431

#print axioms block_053_all_rows
end GPT6RealPanelLog
