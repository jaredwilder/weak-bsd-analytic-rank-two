import PanelLogBase
import RealNodePair_067
import RealNodePair_068
/-! Original 617-cell real log certificate: block 067, rows 536-543.
Each row value and both true endpoint inequalities are checked by Lean.
Python only generated the proof obligations; it is not trusted. -/
namespace GPT6RealPanelLog
open GPT6WitnessBridge FearlessGridWitness
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
private theorem row_l_536 : (witnessRow 536).l = 119581173287777528346410993586016654940 := by decide
private theorem row_u_536 : (witnessRow 536).u = 120251720365585132675303234412112638095 := by decide
theorem row_log_536 : RowLogBounds 536 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_536, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_536).1
  · simpa only [row_u_536, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_537).2.1

private theorem row_l_537 : (witnessRow 537).l = 120251720365585132675303136766739479730 := by decide
private theorem row_u_537 : (witnessRow 537).u = 120924769481830271936161198898794360269 := by decide
theorem row_log_537 : RowLogBounds 537 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_537, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_537).1
  · simpa only [row_u_537, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_538).2.1

private theorem row_l_538 : (witnessRow 538).l = 120924769481830271936161100889412671008 := by decide
private theorem row_u_538 : (witnessRow 538).u = 121600325295802401501297769841963309341 := by decide
theorem row_log_538 : RowLogBounds 538 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_538, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_538).1
  · simpa only [row_u_538, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_539).2.1

private theorem row_l_539 : (witnessRow 539).l = 121600325295802401501297671467895863661 := by decide
private theorem row_u_539 : (witnessRow 539).u = 122278392466790976743025732755479121211 := by decide
theorem row_log_539 : RowLogBounds 539 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_539, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_539).1
  · simpa only [row_u_539, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_540).2.1

private theorem row_l_540 : (witnessRow 540).l = 122278392466790976743025634016048693610 := by decide
private theorem row_u_540 : (witnessRow 540).u = 122958975654085453033657873153201430775 := by decide
theorem row_log_540 : RowLogBounds 540 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_540, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_540).1
  · simpa only [row_u_540, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_541).2.1

private theorem row_l_541 : (witnessRow 541).l = 122958975654085453033657774047730796756 := by decide
private theorem row_u_541 : (witnessRow 541).u = 123642079516975285745506976548989873954 := by decide
theorem row_log_541 : RowLogBounds 541 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_541, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_541).1
  · simpa only [row_u_541, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_542).2.1

private theorem row_l_542 : (witnessRow 542).l = 123642079516975285745506877076801807994 := by decide
private theorem row_u_542 : (witnessRow 542).u = 124327708714749930250885828456704086310 := by decide
theorem row_log_542 : RowLogBounds 542 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_542, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_542).1
  · simpa only [row_u_542, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_543).2.1

private theorem row_l_543 : (witnessRow 543).l = 124327708714749930250885728617121363244 := by decide
private theorem row_u_543 : (witnessRow 543).u = 125015867906698841922107214390203703769 := by decide
theorem row_log_543 : RowLogBounds 543 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_543, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_543).1
  · simpa only [row_u_543, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_544).2.1

theorem block_067_all_rows (i : ℕ)
    (hlo : 536 ≤ i) (hhi : i < 544) : RowLogBounds i := by
  interval_cases i <;> first
    | exact row_log_536
    | exact row_log_537
    | exact row_log_538
    | exact row_log_539
    | exact row_log_540
    | exact row_log_541
    | exact row_log_542
    | exact row_log_543

#print axioms block_067_all_rows
end GPT6RealPanelLog
