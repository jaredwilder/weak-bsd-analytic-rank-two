import PanelLogBase
import RealNodePair_060
import RealNodePair_061
/-! Original 617-cell real log certificate: block 060, rows 480-487.
Each row value and both true endpoint inequalities are checked by Lean.
Python only generated the proof obligations; it is not trusted. -/
namespace GPT6RealPanelLog
open GPT6WitnessBridge FearlessGridWitness
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
private theorem row_l_480 : (witnessRow 480).l = 85880023241422469262591393517069014145 := by decide
private theorem row_u_480 : (witnessRow 480).u = 86417892392698891612603312007907918296 := by decide
theorem row_log_480 : RowLogBounds 480 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_480, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_480).1
  · simpa only [row_u_480, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_481).2.1

private theorem row_l_481 : (witnessRow 481).l = 86417892392698891612603244111722295864 := by decide
private theorem row_u_481 : (witnessRow 481).u = 86958002662203348045064995051072237862 := by decide
theorem row_log_481 : RowLogBounds 481 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_481, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_481).1
  · simpa only [row_u_481, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_482).2.1

private theorem row_l_482 : (witnessRow 482).l = 86958002662203348045064926872255568958 := by decide
private theorem row_u_482 : (witnessRow 482).u = 87500358709225293932289295774584104547 := by decide
theorem row_log_482 : RowLogBounds 482 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_482, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_482).1
  · simpa only [row_u_482, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_483).2.1

private theorem row_l_483 : (witnessRow 483).l = 87500358709225293932289227312438530816 := by decide
private theorem row_u_483 : (witnessRow 483).u = 88044965193054184646588999692304698513 := by decide
theorem row_log_483 : RowLogBounds 483 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_483, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_483).1
  · simpa only [row_u_483, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_484).2.1

private theorem row_l_484 : (witnessRow 484).l = 88044965193054184646588930945686711718 := by decide
private theorem row_u_484 : (witnessRow 484).u = 88591826772979475560276892318101359379 := by decide
theorem row_log_484 : RowLogBounds 484 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_484, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_484).1
  · simpa only [row_u_484, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_485).2.1

private theorem row_l_485 : (witnessRow 485).l = 88591826772979475560276823283797914610 := by decide
private theorem row_u_485 : (witnessRow 485).u = 89140948108290622045665759165869922364 := by decide
theorem row_log_485 : RowLogBounds 485 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_485, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_485).1
  · simpa only [row_u_485, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_486).2.1

private theorem row_l_486 : (witnessRow 486).l = 89140948108290622045665689831596302400 := by decide
private theorem row_u_486 : (witnessRow 486).u = 89692333858277079475068385749630808413 := by decide
theorem row_log_486 : RowLogBounds 486 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_486, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_486).1
  · simpa only [row_u_486, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_487).2.1

private theorem row_l_487 : (witnessRow 487).l = 89692333858277079475068316065433747719 := by decide
private theorem row_u_487 : (witnessRow 487).u = 90245988682228303220797557583921028036 := by decide
theorem row_log_487 : RowLogBounds 487 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_487, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_487).1
  · simpa only [row_u_487, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_488).2.1

theorem block_060_all_rows (i : ℕ)
    (hlo : 480 ≤ i) (hhi : i < 488) : RowLogBounds i := by
  interval_cases i <;> first
    | exact row_log_480
    | exact row_log_481
    | exact row_log_482
    | exact row_log_483
    | exact row_log_484
    | exact row_log_485
    | exact row_log_486
    | exact row_log_487

#print axioms block_060_all_rows
end GPT6RealPanelLog
