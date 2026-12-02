import PanelLogBase
import RealNodePair_076
import RealNodePair_077
/-! Original 617-cell real log certificate: block 076, rows 608-615.
Each row value and both true endpoint inequalities are checked by Lean.
Python only generated the proof obligations; it is not trusted. -/
namespace GPT6RealPanelLog
open GPT6WitnessBridge FearlessGridWitness
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
private theorem row_l_608 : (witnessRow 608).l = 174533653159382730865811660203194542815 := by decide
private theorem row_u_608 : (witnessRow 608).u = 175396256148540781927722826904531832185 := by decide
theorem row_log_608 : RowLogBounds 608 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_608, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_608).1
  · simpa only [row_u_608, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_609).2.1

private theorem row_l_609 : (witnessRow 609).l = 175396256148540781927722684574893552119 := by decide
private theorem row_u_609 : (witnessRow 609).u = 176261696644977154728120229683789686551 := by decide
theorem row_log_609 : RowLogBounds 609 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_609, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_609).1
  · simpa only [row_u_609, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_610).2.1

private theorem row_l_610 : (witnessRow 610).l = 176261696644977154728120086886346830189 := by decide
private theorem row_u_610 : (witnessRow 610).u = 177129979307981304639316795917428967554 := by decide
theorem row_log_610 : RowLogBounds 610 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_610, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_610).1
  · simpa only [row_u_610, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_611).2.1

private theorem row_l_611 : (witnessRow 611).l = 177129979307981304639316652651414013030 := by decide
private theorem row_u_611 : (witnessRow 611).u = 178001108796842687033625311119309311191 := by decide
theorem row_log_611 : RowLogBounds 611 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_611, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_611).1
  · simpa only [row_u_611, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_612).2.1

private theorem row_l_612 : (witnessRow 612).l = 178001108796842687033625167383954736641 := by decide
private theorem row_u_612 : (witnessRow 612).u = 178875089770850757283358560803290352173 := by decide
theorem row_log_612 : RowLogBounds 612 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_612, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_612).1
  · simpa only [row_u_612, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_613).2.1

private theorem row_l_613 : (witnessRow 613).l = 178875089770850757283358416597828635721 := by decide
private theorem row_u_613 : (witnessRow 613).u = 179751926889294970760829330483231726496 := by decide
theorem row_log_613 : RowLogBounds 613 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_613, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_613).1
  · simpa only [row_u_613, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_614).2.1

private theorem row_l_614 : (witnessRow 614).l = 179751926889294970760829185806895346279 := by decide
private theorem row_u_614 : (witnessRow 614).u = 180631624811464782838350405672993070188 := by decide
theorem row_log_614 : RowLogBounds 614 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_614, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_614).1
  · simpa only [row_u_614, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_615).2.1

private theorem row_l_615 : (witnessRow 615).l = 180631624811464782838350260525014503899 := by decide
private theorem row_u_615 : (witnessRow 615).u = 181514188196649648888234571886434017914 := by decide
theorem row_log_615 : RowLogBounds 615 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_615, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_615).1
  · simpa only [row_u_615, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_616).2.1

theorem block_076_all_rows (i : ℕ)
    (hlo : 608 ≤ i) (hhi : i < 616) : RowLogBounds i := by
  interval_cases i <;> first
    | exact row_log_608
    | exact row_log_609
    | exact row_log_610
    | exact row_log_611
    | exact row_log_612
    | exact row_log_613
    | exact row_log_614
    | exact row_log_615

#print axioms block_076_all_rows
end GPT6RealPanelLog
