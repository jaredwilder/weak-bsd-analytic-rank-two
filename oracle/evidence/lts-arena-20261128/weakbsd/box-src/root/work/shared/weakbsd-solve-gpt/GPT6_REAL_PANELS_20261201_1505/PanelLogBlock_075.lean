import PanelLogBase
import RealNodePair_075
import RealNodePair_076
/-! Original 617-cell real log certificate: block 075, rows 600-607.
Each row value and both true endpoint inequalities are checked by Lean.
Python only generated the proof obligations; it is not trusted. -/
namespace GPT6RealPanelLog
open GPT6WitnessBridge FearlessGridWitness
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
private theorem row_l_600 : (witnessRow 600).l = 167734420393403260278498809397599893151 := by decide
private theorem row_u_600 : (witnessRow 600).u = 168574491058755130835779227365044085867 := by decide
theorem row_log_600 : RowLogBounds 600 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_600, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_600).1
  · simpa only [row_u_600, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_601).2.1

private theorem row_l_601 : (witnessRow 601).l = 168574491058755130835779088750211629097 := by decide
private theorem row_u_601 : (witnessRow 601).u = 169417361957069680153043601008197408242 := by decide
theorem row_log_601 : RowLogBounds 601 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_601, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_601).1
  · simpa only [row_u_601, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_602).2.1

private theorem row_l_602 : (witnessRow 602).l = 169417361957069680153043461931700550090 := by decide
private theorem row_u_602 : (witnessRow 602).u = 170263037747636363602604853994855072245 := by decide
theorem row_log_602 : RowLogBounds 602 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_602, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_602).1
  · simpa only [row_u_602, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_603).2.1

private theorem row_l_603 : (witnessRow 603).l = 170263037747636363602604714455926290835 := by decide
private theorem row_u_603 : (witnessRow 603).u = 171111523089744636556775771838876713865 := by decide
theorem row_log_603 : RowLogBounds 603 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_603, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_603).1
  · simpa only [row_u_603, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_604).2.1

private theorem row_l_604 : (witnessRow 604).l = 171111523089744636556775631836748487343 := by decide
private theorem row_u_604 : (witnessRow 604).u = 171962822642683954387869140054121969104 := by decide
theorem row_log_604 : RowLogBounds 604 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_604, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_604).1
  · simpa only [row_u_604, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_605).2.1

private theorem row_l_605 : (witnessRow 605).l = 171962822642683954387868999588026775175 := by decide
private theorem row_u_605 : (witnessRow 605).u = 172816941065743772468197744154450472686 := by decide
theorem row_log_605 : RowLogBounds 605 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_605, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_605).1
  · simpa only [row_u_605, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_606).2.1

private theorem row_l_606 : (witnessRow 606).l = 172816941065743772468197603223620790349 := by decide
private theorem row_u_606 : (witnessRow 606).u = 173673883018213546170074369653721860602 := by decide
theorem row_log_606 : RowLogBounds 606 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_606, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_606).1
  · simpa only [row_u_606, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_607).2.1

private theorem row_l_607 : (witnessRow 607).l = 173673883018213546170074228257390167549 := by decide
private theorem row_u_607 : (witnessRow 607).u = 174533653159382730865811802065795768871 := by decide
theorem row_log_607 : RowLogBounds 607 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_607, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_607).1
  · simpa only [row_u_607, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_608).2.1

theorem block_075_all_rows (i : ℕ)
    (hlo : 600 ≤ i) (hhi : i < 608) : RowLogBounds i := by
  interval_cases i <;> first
    | exact row_log_600
    | exact row_log_601
    | exact row_log_602
    | exact row_log_603
    | exact row_log_604
    | exact row_log_605
    | exact row_log_606
    | exact row_log_607

#print axioms block_075_all_rows
end GPT6RealPanelLog
