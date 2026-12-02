import PanelLogBase
import RealNodePair_074
import RealNodePair_075
/-! Original 617-cell real log certificate: block 074, rows 592-599.
Each row value and both true endpoint inequalities are checked by Lean.
Python only generated the proof obligations; it is not trusted. -/
namespace GPT6RealPanelLog
open GPT6WitnessBridge FearlessGridWitness
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
private theorem row_l_592 : (witnessRow 592).l = 161114104342510086502149698504614140468 := by decide
private theorem row_u_592 : (witnessRow 592).u = 161931940878580920382817632886433359961 := by decide
theorem row_log_592 : RowLogBounds 592 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_592, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_592).1
  · simpa only [row_u_592, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_593).2.1

private theorem row_l_593 : (witnessRow 593).l = 161931940878580920382817505370520723771 := by decide
private theorem row_u_593 : (witnessRow 593).u = 162752540373298790044967250287290822908 := by decide
theorem row_log_593 : RowLogBounds 593 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_593, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_593).1
  · simpa only [row_u_593, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_594).2.1

private theorem row_l_594 : (witnessRow 594).l = 162752540373298790044967120855372521089 := by decide
private theorem row_u_594 : (witnessRow 594).u = 163575907485953150860911462941151834721 := by decide
theorem row_log_594 : RowLogBounds 594 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_594, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_594).1
  · simpa only [row_u_594, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_595).2.1

private theorem row_l_595 : (witnessRow 595).l = 163575907485953150860911327558360952576 := by decide
private theorem row_u_595 : (witnessRow 595).u = 164402046875833458202963056316755361370 := by decide
theorem row_log_595 : RowLogBounds 595 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_595, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_595).1
  · simpa only [row_u_595, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_596).2.1

private theorem row_l_596 : (witnessRow 596).l = 164402046875833458202962919998732083583 := by decide
private theorem row_u_596 : (witnessRow 596).u = 165230963202229167443434815950281506675 := by decide
theorem row_log_596 : RowLogBounds 596 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_596, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_596).1
  · simpa only [row_u_596, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_597).2.1

private theorem row_l_597 : (witnessRow 597).l = 165230963202229167443434679174431436816 := by decide
private theorem row_u_597 : (witnessRow 597).u = 166062661124429733954639527358013816161 := by decide
theorem row_log_597 : RowLogBounds 597 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_597, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_597).1
  · simpa only [row_u_597, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_598).2.1

private theorem row_l_598 : (witnessRow 598).l = 166062661124429733954639390123569432365 := by decide
private theorem row_u_598 : (witnessRow 598).u = 166897145301724613108889976053811925814 := by decide
theorem row_log_598 : RowLogBounds 598 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_598, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_598).1
  · simpa only [row_u_598, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_599).2.1

private theorem row_l_599 : (witnessRow 599).l = 166897145301724613108889838360005706240 := by decide
private theorem row_u_599 : (witnessRow 599).u = 167734420393403260278498947551535470391 := by decide
theorem row_log_599 : RowLogBounds 599 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_599, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_599).1
  · simpa only [row_u_599, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_600).2.1

theorem block_074_all_rows (i : ℕ)
    (hlo : 592 ≤ i) (hhi : i < 600) : RowLogBounds i := by
  interval_cases i <;> first
    | exact row_log_592
    | exact row_log_593
    | exact row_log_594
    | exact row_log_595
    | exact row_log_596
    | exact row_log_597
    | exact row_log_598
    | exact row_log_599

#print axioms block_074_all_rows
end GPT6RealPanelLog
