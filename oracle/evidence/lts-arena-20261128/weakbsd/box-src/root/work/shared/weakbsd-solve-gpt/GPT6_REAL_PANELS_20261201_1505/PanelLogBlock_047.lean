import PanelLogBase
import RealNodePair_047
import RealNodePair_048
/-! Original 617-cell real log certificate: block 047, rows 376-383.
Each row value and both true endpoint inequalities are checked by Lean.
Python only generated the proof obligations; it is not trusted. -/
namespace GPT6RealPanelLog
open GPT6WitnessBridge FearlessGridWitness
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
private theorem row_l_376 : (witnessRow 376).l = 41279266912010208454861233217081390061 := by decide
private theorem row_u_376 : (witnessRow 376).u = 41609499487997419057899476366879614561 := by decide
theorem row_log_376 : RowLogBounds 376 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_376, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_376).1
  · simpa only [row_u_376, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_377).2.1

private theorem row_l_377 : (witnessRow 377).l = 41609499487997419057899444282415354465 := by decide
private theorem row_u_377 : (witnessRow 377).u = 41941488616109305022857826327297627638 := by decide
theorem row_log_377 : RowLogBounds 377 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_377, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_377).1
  · simpa only [row_u_377, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_378).2.1

private theorem row_l_378 : (witnessRow 378).l = 41941488616109305022857794072313940180 := by decide
private theorem row_u_378 : (witnessRow 378).u = 42275238955635321722049100526661258631 := by decide
theorem row_log_378 : RowLogBounds 378 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_378, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_378).1
  · simpa only [row_u_378, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_379).2.1

private theorem row_l_379 : (witnessRow 379).l = 42275238955635321722049068100360650101 := by decide
private theorem row_u_379 : (witnessRow 379).u = 42610755165864924527786084478834939203 := by decide
theorem row_log_379 : RowLogBounds 379 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_379, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_379).1
  · simpa only [row_u_379, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_380).2.1

private theorem row_l_380 : (witnessRow 380).l = 42610755165864924527786051879132221832 := by decide
private theorem row_u_380 : (witnessRow 380).u = 42948041906087568812381563697700856258 := by decide
theorem row_log_380 : RowLogBounds 380 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_380, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_380).1
  · simpa only [row_u_380, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_381).2.1

private theorem row_l_381 : (witnessRow 381).l = 42948041906087568812381530916862169309 := by decide
private theorem row_u_381 : (witnessRow 381).u = 43287103835592709948148323697218884992 := by decide
theorem row_log_381 : RowLogBounds 381 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_381, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_381).1
  · simpa only [row_u_381, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_382).2.1

private theorem row_l_382 : (witnessRow 382).l = 43287103835592709948148290704037424802 := by decide
private theorem row_u_382 : (witnessRow 382).u = 43627945613669803307399149991671282426 := by decide
theorem row_log_382 : RowLogBounds 382 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_382, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_382).1
  · simpa only [row_u_382, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_383).2.1

private theorem row_l_383 : (witnessRow 383).l = 43627945613669803307399116662241206241 := by decide
private theorem row_u_383 : (witnessRow 383).u = 43970571899608304262446828096612919484 := by decide
theorem row_log_383 : RowLogBounds 383 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_383, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_383).1
  · simpa only [row_u_383, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_384).2.1

theorem block_047_all_rows (i : ℕ)
    (hlo : 376 ≤ i) (hhi : i < 384) : RowLogBounds i := by
  interval_cases i <;> first
    | exact row_log_376
    | exact row_log_377
    | exact row_log_378
    | exact row_log_379
    | exact row_log_380
    | exact row_log_381
    | exact row_log_382
    | exact row_log_383

#print axioms block_047_all_rows
end GPT6RealPanelLog
