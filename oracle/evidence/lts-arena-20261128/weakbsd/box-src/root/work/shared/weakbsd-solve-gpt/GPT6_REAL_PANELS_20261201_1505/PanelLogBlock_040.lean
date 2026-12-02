import PanelLogBase
import RealNodePair_040
import RealNodePair_041
/-! Original 617-cell real log certificate: block 040, rows 320-327.
Each row value and both true endpoint inequalities are checked by Lean.
Python only generated the proof obligations; it is not trusted. -/
namespace GPT6RealPanelLog
open GPT6WitnessBridge FearlessGridWitness
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
private theorem row_l_320 : (witnessRow 320).l = 25445932812273324225953004719749408105 := by decide
private theorem row_u_320 : (witnessRow 320).u = 25685234695249488772669148274598822889 := by decide
theorem row_log_320 : RowLogBounds 320 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_320, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_320).1
  · simpa only [row_u_320, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_321).2.1

private theorem row_l_321 : (witnessRow 321).l = 25685234695249488772669127340011064213 := by decide
private theorem row_u_321 : (witnessRow 321).u = 25926032210140827831789420974035872142 := by decide
theorem row_log_321 : RowLogBounds 321 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_321, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_321).1
  · simpa only [row_u_321, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_322).2.1

private theorem row_l_322 : (witnessRow 322).l = 25926032210140827831789399908811377446 := by decide
private theorem row_u_322 : (witnessRow 322).u = 26168330016236796775626629136277549068 := by decide
theorem row_log_322 : RowLogBounds 322 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_322, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_322).1
  · simpa only [row_u_322, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_323).2.1

private theorem row_l_323 : (witnessRow 323).l = 26168330016236796775626607940009983127 := by decide
private theorem row_u_323 : (witnessRow 323).u = 26412132772826850976493558275183489372 := by decide
theorem row_log_323 : RowLogBounds 323 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_323, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_323).1
  · simpa only [row_u_323, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_324).2.1

private theorem row_l_324 : (witnessRow 324).l = 26412132772826850976493536947466516955 := by decide
private theorem row_u_324 : (witnessRow 324).u = 26657445139200445806702993904613328365 := by decide
theorem row_log_324 : RowLogBounds 324 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_324, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_324).1
  · simpa only [row_u_324, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_325).2.1

private theorem row_l_325 : (witnessRow 325).l = 26657445139200445806702972445040614616 := by decide
private theorem row_u_325 : (witnessRow 325).u = 26904271774647036638567721538426701762 := by decide
theorem row_log_325 : RowLogBounds 325 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_325, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_325).1
  · simpa only [row_u_325, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_326).2.1

private theorem row_l_326 : (witnessRow 326).l = 26904271774647036638567699946591911453 := by decide
private theorem row_u_326 : (witnessRow 326).u = 27152617338456078844400526690483245244 := by decide
theorem row_log_326 : RowLogBounds 326 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_326, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_326).1
  · simpa only [row_u_326, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_327).2.1

private theorem row_l_327 : (witnessRow 327).l = 27152617338456078844400504965980043143 := by decide
private theorem row_u_327 : (witnessRow 327).u = 27402486489917027796514194874642594142 := by decide
theorem row_log_327 : RowLogBounds 327 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_327, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_327).1
  · simpa only [row_u_327, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_328).2.1

theorem block_040_all_rows (i : ℕ)
    (hlo : 320 ≤ i) (hhi : i < 328) : RowLogBounds i := by
  interval_cases i <;> first
    | exact row_log_320
    | exact row_log_321
    | exact row_log_322
    | exact row_log_323
    | exact row_log_324
    | exact row_log_325
    | exact row_log_326
    | exact row_log_327

#print axioms block_040_all_rows
end GPT6RealPanelLog
