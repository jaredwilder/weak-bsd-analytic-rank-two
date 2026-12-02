import PanelLogBase
import RealNodePair_048
import RealNodePair_049
/-! Original 617-cell real log certificate: block 048, rows 384-391.
Each row value and both true endpoint inequalities are checked by Lean.
Python only generated the proof obligations; it is not trusted. -/
namespace GPT6RealPanelLog
open GPT6WitnessBridge FearlessGridWitness
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
private theorem row_l_384 : (witnessRow 384).l = 43970571899608304262446793958094474603 := by decide
private theorem row_u_384 : (witnessRow 384).u = 44314987352697668185604143532391076308 := by decide
theorem row_log_384 : RowLogBounds 384 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_384, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_384).1
  · simpa only [row_u_384, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_385).2.1

private theorem row_l_385 : (witnessRow 385).l = 44314987352697668185604106856681888209 := by decide
private theorem row_u_385 : (witnessRow 385).u = 44661196632227350449183881793182600515 := by decide
theorem row_log_385 : RowLogBounds 385 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_385, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_385).1
  · simpa only [row_u_385, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_386).2.1

private theorem row_l_386 : (witnessRow 386).l = 44661196632227350449183844795107169299 := by decide
private theorem row_u_386 : (witnessRow 386).u = 45009204397486806425498828403131924260 := by decide
theorem row_log_386 : RowLogBounds 386 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_386, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_386).1
  · simpa only [row_u_386, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_387).2.1

private theorem row_l_387 : (witnessRow 387).l = 45009204397486806425498791213108304626 := by decide
private theorem row_u_387 : (witnessRow 387).u = 45359015307765491486861768876762626591 := by decide
theorem row_log_387 : RowLogBounds 387 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_387, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_387).1
  · simpa only [row_u_387, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_388).2.1

private theorem row_l_388 : (witnessRow 388).l = 45359015307765491486861731494294186389 := by decide
private theorem row_u_388 : (witnessRow 388).u = 45710634022352861005585488727934342724 := by decide
theorem row_log_388 : RowLogBounds 388 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_388, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_388).1
  · simpa only [row_u_388, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_389).2.1

private theorem row_l_389 : (witnessRow 389).l = 45710634022352861005585451152524450334 := by decide
private theorem row_u_389 : (witnessRow 389).u = 46064065200538370353982773470506708405 := by decide
theorem row_log_389 : RowLogBounds 389 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_389, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_389).1
  · simpa only [row_u_389, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_390).2.1

private theorem row_l_390 : (witnessRow 390).l = 46064065200538370353982735701658732216 := by decide
private theorem row_u_390 : (witnessRow 390).u = 46419313501611474904366408618339359215 := by decide
theorem row_log_390 : RowLogBounds 390 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_390, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_390).1
  · simpa only [row_u_390, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_391).2.1

private theorem row_l_391 : (witnessRow 391).l = 46419313501611474904366370655556667249 := by decide
private theorem row_u_391 : (witnessRow 391).u = 46776383584861630029049179685291930904 := by decide
theorem row_log_391 : RowLogBounds 391 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_391, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_391).1
  · simpa only [row_u_391, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_392).2.1

theorem block_048_all_rows (i : ℕ)
    (hlo : 384 ≤ i) (hhi : i < 392) : RowLogBounds i := by
  interval_cases i <;> first
    | exact row_log_384
    | exact row_log_385
    | exact row_log_386
    | exact row_log_387
    | exact row_log_388
    | exact row_log_389
    | exact row_log_390
    | exact row_log_391

#print axioms block_048_all_rows
end GPT6RealPanelLog
