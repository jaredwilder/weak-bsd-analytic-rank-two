import PanelLogBase
import RealNodePair_046
import RealNodePair_047
/-! Original 617-cell real log certificate: block 046, rows 368-375.
Each row value and both true endpoint inequalities are checked by Lean.
Python only generated the proof obligations; it is not trusted. -/
namespace GPT6RealPanelLog
open GPT6WitnessBridge FearlessGridWitness
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
private theorem row_l_368 : (witnessRow 368).l = 38700083065866191982146277117932358002 := by decide
private theorem row_u_368 : (witnessRow 368).u = 39016430959276393093083687622381097088 := by decide
theorem row_log_368 : RowLogBounds 368 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_368, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_368).1
  · simpa only [row_u_368, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_369).2.1

private theorem row_l_369 : (witnessRow 369).l = 39016430959276393093083656885162106509 := by decide
private theorem row_u_369 : (witnessRow 369).u = 39334498130495626587438922170190215618 := by decide
theorem row_log_369 : RowLogBounds 369 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_369, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_369).1
  · simpa only [row_u_369, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_370).2.1

private theorem row_l_370 : (witnessRow 370).l = 39334498130495626587438891266148090415 := by decide
private theorem row_u_370 : (witnessRow 370).u = 39654289238813347837524796846066688562 := by decide
theorem row_log_370 : RowLogBounds 370 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_370, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_370).1
  · simpa only [row_u_370, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_371).2.1

private theorem row_l_371 : (witnessRow 371).l = 39654289238813347837524765774749945284 := by decide
private theorem row_u_371 : (witnessRow 371).u = 39975808943519012215654097163870151665 := by decide
theorem row_log_371 : RowLogBounds 371 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_371, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_371).1
  · simpa only [row_u_371, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_372).2.1

private theorem row_l_372 : (witnessRow 372).l = 39975808943519012215654065924827305717 := by decide
private theorem row_u_372 : (witnessRow 372).u = 40299061903902075094139608637460240162 := by decide
theorem row_log_372 : RowLogBounds 372 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_372, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_372).1
  · simpa only [row_u_372, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_373).2.1

private theorem row_l_373 : (witnessRow 373).l = 40299061903902075094139577230239801043 := by decide
private theorem row_u_373 : (witnessRow 373).u = 40624052779251991845294116780696589957 := by decide
theorem row_log_373 : RowLogBounds 373 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_373, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_373).1
  · simpa only [row_u_373, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_374).2.1

private theorem row_l_374 : (witnessRow 374).l = 40624052779251991845294085204847020822 := by decide
private theorem row_u_374 : (witnessRow 374).u = 40950786228858217841430407107438837456 := by decide
theorem row_log_374 : RowLogBounds 374 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_374, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_374).1
  · simpa only [row_u_374, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_375).2.1

private theorem row_l_375 : (witnessRow 375).l = 40950786228858217841430375362508294863 := by decide
private theorem row_u_375 : (witnessRow 375).u = 41279266912010208454861265131546623235 := by decide
theorem row_log_375 : RowLogBounds 375 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_375, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_375).1
  · simpa only [row_u_375, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_376).2.1

theorem block_046_all_rows (i : ℕ)
    (hlo : 368 ≤ i) (hhi : i < 376) : RowLogBounds i := by
  interval_cases i <;> first
    | exact row_log_368
    | exact row_log_369
    | exact row_log_370
    | exact row_log_371
    | exact row_log_372
    | exact row_log_373
    | exact row_log_374
    | exact row_log_375

#print axioms block_046_all_rows
end GPT6RealPanelLog
