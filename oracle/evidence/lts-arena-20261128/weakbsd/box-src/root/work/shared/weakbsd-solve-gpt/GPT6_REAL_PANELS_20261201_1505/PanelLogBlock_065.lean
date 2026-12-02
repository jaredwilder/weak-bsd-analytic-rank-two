import PanelLogBase
import RealNodePair_065
import RealNodePair_066
/-! Original 617-cell real log certificate: block 065, rows 520-527.
Each row value and both true endpoint inequalities are checked by Lean.
Python only generated the proof obligations; it is not trusted. -/
namespace GPT6RealPanelLog
open GPT6WitnessBridge FearlessGridWitness
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
private theorem row_l_520 : (witnessRow 520).l = 109188895290165026024255377559887396429 := by decide
private theorem row_u_520 : (witnessRow 520).u = 109820043416338002076233301368330757013 := by decide
theorem row_log_520 : RowLogBounds 520 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_520, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_520).1
  · simpa only [row_u_520, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_521).2.1

private theorem row_l_521 : (witnessRow 521).l = 109820043416338002076233215560581610951 := by decide
private theorem row_u_521 : (witnessRow 521).u = 110453619032317227103172392436315319287 := by decide
theorem row_log_521 : RowLogBounds 521 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_521, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_521).1
  · simpa only [row_u_521, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_522).2.1

private theorem row_l_522 : (witnessRow 522).l = 110453619032317227103172306225268237526 := by decide
private theorem row_u_522 : (witnessRow 522).u = 111089626797392156477385521740043832860 := by decide
theorem row_log_522 : RowLogBounds 522 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_522, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_522).1
  · simpa only [row_u_522, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_523).2.1

private theorem row_l_523 : (witnessRow 523).l = 111089626797392156477385434898536458257 := by decide
private theorem row_u_523 : (witnessRow 523).u = 111728071370852245571185474796480851255 := by decide
theorem row_log_523 : RowLogBounds 523 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_523, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_523).1
  · simpa only [row_u_523, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_524).2.1

private theorem row_l_524 : (witnessRow 524).l = 111728071370852245571185386457888046121 := by decide
private theorem row_u_524 : (witnessRow 524).u = 112368957411986949756885037131357090364 := by decide
theorem row_log_524 : RowLogBounds 524 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_524, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_524).1
  · simpa only [row_u_524, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_525).2.1

private theorem row_l_525 : (witnessRow 525).l = 112368957411986949756884944130898656530 := by decide
private theorem row_u_525 : (witnessRow 525).u = 113012289580085724406796994222914893866 := by decide
theorem row_log_525 : RowLogBounds 525 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_525, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_525).1
  · simpa only [row_u_525, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_526).2.1

private theorem row_l_526 : (witnessRow 526).l = 113012289580085724406796900536938717958 := by decide
private theorem row_u_526 : (witnessRow 526).u = 113658072534438024893234131602973068033 := by decide
theorem row_log_526 : RowLogBounds 526 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_526, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_526).1
  · simpa only [row_u_526, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_527).2.1

private theorem row_l_527 : (witnessRow 527).l = 113658072534438024893234037560437837810 := by decide
private theorem row_u_527 : (witnessRow 527).u = 114306310934333306588509234787062478117 := by decide
theorem row_log_527 : RowLogBounds 527 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_527, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_527).1
  · simpa only [row_u_527, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_528).2.1

theorem block_065_all_rows (i : ℕ)
    (hlo : 520 ≤ i) (hhi : i < 528) : RowLogBounds i := by
  interval_cases i <;> first
    | exact row_log_520
    | exact row_log_521
    | exact row_log_522
    | exact row_log_523
    | exact row_log_524
    | exact row_log_525
    | exact row_log_526
    | exact row_log_527

#print axioms block_065_all_rows
end GPT6RealPanelLog
