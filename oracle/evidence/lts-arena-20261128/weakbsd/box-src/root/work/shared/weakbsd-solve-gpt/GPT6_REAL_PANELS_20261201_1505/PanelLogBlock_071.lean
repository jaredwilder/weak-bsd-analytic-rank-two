import PanelLogBase
import RealNodePair_071
import RealNodePair_072
/-! Original 617-cell real log certificate: block 071, rows 568-575.
Each row value and both true endpoint inequalities are checked by Lean.
Python only generated the proof obligations; it is not trusted. -/
namespace GPT6RealPanelLog
open GPT6WitnessBridge FearlessGridWitness
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
private theorem row_l_568 : (witnessRow 568).l = 142302800918336839797422904072719823288 := by decide
private theorem row_u_568 : (witnessRow 568).u = 143055724233715426616363049182877921800 := by decide
theorem row_log_568 : RowLogBounds 568 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_568, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_568).1
  · simpa only [row_u_568, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_569).2.1

private theorem row_l_569 : (witnessRow 569).l = 143055724233715426616362932244691421353 := by decide
private theorem row_u_569 : (witnessRow 569).u = 143811298684794120281278035151655014900 := by decide
theorem row_log_569 : RowLogBounds 569 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_569, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_569).1
  · simpa only [row_u_569, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_570).2.1

private theorem row_l_570 : (witnessRow 570).l = 143811298684794120281277917802076795167 := by decide
private theorem row_u_570 : (witnessRow 570).u = 144569528930862376164480764020427892090 := by decide
theorem row_log_570 : RowLogBounds 570 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_570, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_570).1
  · simpa only [row_u_570, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_571).2.1

private theorem row_l_571 : (witnessRow 571).l = 144569528930862376164480646258735579564 := by decide
private theorem row_u_571 : (witnessRow 571).u = 145330419631209649638284021303056189318 := by decide
theorem row_log_571 : RowLogBounds 571 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_571, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_571).1
  · simpa only [row_u_571, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_572).2.1

private theorem row_l_572 : (witnessRow 572).l = 145330419631209649638283903128527410478 := by decide
private theorem row_u_572 : (witnessRow 572).u = 146093975445125396075000592513399542546 := by decide
theorem row_log_572 : RowLogBounds 572 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_572, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_572).1
  · simpa only [row_u_572, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_573).2.1

private theorem row_l_573 : (witnessRow 573).l = 146093975445125396075000473925311923873 := by decide
private theorem row_u_573 : (witnessRow 573).u = 146860201031899070846943263165317586568 := by decide
theorem row_log_573 : RowLogBounds 573 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_573, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_573).1
  · simpa only [row_u_573, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_574).2.1

private theorem row_l_574 : (witnessRow 574).l = 146860201031899070846943144162948754554 := by decide
private theorem row_u_574 : (witnessRow 574).u = 147629101050820129326424818772669957368 := by decide
theorem row_log_574 : RowLogBounds 574 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_574, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_574).1
  · simpa only [row_u_574, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_575).2.1

private theorem row_l_575 : (witnessRow 575).l = 147629101050820129326424699355297538471 := by decide
private theorem row_u_575 : (witnessRow 575).u = 148400680161178026885758044849316290877 := by decide
theorem row_log_575 : RowLogBounds 575 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_575, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_575).1
  · simpa only [row_u_575, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_576).2.1

theorem block_071_all_rows (i : ℕ)
    (hlo : 568 ≤ i) (hhi : i < 576) : RowLogBounds i := by
  interval_cases i <;> first
    | exact row_log_568
    | exact row_log_569
    | exact row_log_570
    | exact row_log_571
    | exact row_log_572
    | exact row_log_573
    | exact row_log_574
    | exact row_log_575

#print axioms block_071_all_rows
end GPT6RealPanelLog
