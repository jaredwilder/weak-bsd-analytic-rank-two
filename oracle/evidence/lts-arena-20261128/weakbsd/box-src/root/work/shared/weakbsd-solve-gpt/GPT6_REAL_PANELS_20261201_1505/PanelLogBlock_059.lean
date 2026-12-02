import PanelLogBase
import RealNodePair_059
import RealNodePair_060
/-! Original 617-cell real log certificate: block 059, rows 472-479.
Each row value and both true endpoint inequalities are checked by Lean.
Python only generated the proof obligations; it is not trusted. -/
namespace GPT6RealPanelLog
open GPT6WitnessBridge FearlessGridWitness
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
private theorem row_l_472 : (witnessRow 472).l = 81657191172685672753156285069075902060 := by decide
private theorem row_u_472 : (witnessRow 472).u = 82177299112558215846829822491936726370 := by decide
theorem row_log_472 : RowLogBounds 472 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_472, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_472).1
  · simpa only [row_u_472, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_473).2.1

private theorem row_l_473 : (witnessRow 473).l = 82177299112558215846829756835475274163 := by decide
private theorem row_u_473 : (witnessRow 473).u = 82699610896343150044450842591270283550 := by decide
theorem row_log_473 : RowLogBounds 473 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_473, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_473).1
  · simpa only [row_u_473, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_474).2.1

private theorem row_l_474 : (witnessRow 474).l = 82699610896343150044450776656898194204 := by decide
private theorem row_u_474 : (witnessRow 474).u = 83224131183329930718332196260073952469 := by decide
theorem row_log_474 : RowLogBounds 474 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_474, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_474).1
  · simpa only [row_u_474, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_475).2.1

private theorem row_l_475 : (witnessRow 475).l = 83224131183329930718332130047204297235 := by decide
private theorem row_u_475 : (witnessRow 475).u = 83750864632808013240786669012207368948 := by decide
theorem row_log_475 : RowLogBounds 475 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_475, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_475).1
  · simpa only [row_u_475, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_476).2.1

private theorem row_l_476 : (witnessRow 476).l = 83750864632808013240786602520253219083 := by decide
private theorem row_u_476 : (witnessRow 476).u = 84279815904066852984127046361530168055 := by decide
theorem row_log_476 : RowLogBounds 476 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_476, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_476).1
  · simpa only [row_u_476, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_477).2.1

private theorem row_l_477 : (witnessRow 477).l = 84279815904066852984126979589904593720 := by decide
private theorem row_u_477 : (witnessRow 477).u = 84810989656395905320666113821901985599 := by decide
theorem row_log_477 : RowLogBounds 477 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_477, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_477).1
  · simpa only [row_u_477, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_478).2.1

private theorem row_l_478 : (witnessRow 478).l = 84810989656395905320666046770018046762 := by decide
private theorem row_u_478 : (witnessRow 478).u = 85344390549084625622716656907182457714 := by decide
theorem row_log_478 : RowLogBounds 478 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_478, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_478).1
  · simpa only [row_u_478, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_479).2.1

private theorem row_l_479 : (witnessRow 479).l = 85344390549084625622716589574453139381 := by decide
private theorem row_u_479 : (witnessRow 479).u = 85880023241422469262591461131231220517 := by decide
theorem row_log_479 : RowLogBounds 479 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_479, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_479).1
  · simpa only [row_u_479, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_480).2.1

theorem block_059_all_rows (i : ℕ)
    (hlo : 472 ≤ i) (hhi : i < 480) : RowLogBounds i := by
  interval_cases i <;> first
    | exact row_log_472
    | exact row_log_473
    | exact row_log_474
    | exact row_log_475
    | exact row_log_476
    | exact row_log_477
    | exact row_log_478
    | exact row_log_479

#print axioms block_059_all_rows
end GPT6RealPanelLog
