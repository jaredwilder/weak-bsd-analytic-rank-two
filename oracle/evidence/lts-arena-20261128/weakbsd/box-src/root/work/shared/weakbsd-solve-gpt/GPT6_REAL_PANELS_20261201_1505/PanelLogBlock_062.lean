import PanelLogBase
import RealNodePair_062
import RealNodePair_063
/-! Original 617-cell real log certificate: block 062, rows 496-503.
Each row value and both true endpoint inequalities are checked by Lean.
Python only generated the proof obligations; it is not trusted. -/
namespace GPT6RealPanelLog
open GPT6WitnessBridge FearlessGridWitness
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
private theorem row_l_496 : (witnessRow 496).l = 94757473051304325251920745174424958275 := by decide
private theorem row_u_496 : (witnessRow 496).u = 95331759208963937598664250128674381115 := by decide
theorem row_log_496 : RowLogBounds 496 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_496, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_496).1
  · simpa only [row_u_496, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_497).2.1

private theorem row_l_497 : (witnessRow 497).l = 95331759208963937598664172064341599751 := by decide
private theorem row_u_497 : (witnessRow 497).u = 95908361033482869984862077720659117855 := by decide
theorem row_log_497 : RowLogBounds 497 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_497, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_497).1
  · simpa only [row_u_497, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_498).2.1

private theorem row_l_498 : (witnessRow 498).l = 95908361033482869984861999341868113541 := by decide
private theorem row_u_498 : (witnessRow 498).u = 96487283184150577782827091214745439038 := by decide
theorem row_log_498 : RowLogBounds 498 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_498, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_498).1
  · simpa only [row_u_498, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_499).2.1

private theorem row_l_499 : (witnessRow 499).l = 96487283184150577782827012520864135545 := by decide
private theorem row_u_499 : (witnessRow 499).u = 97068530320256516364872076124792980512 := by decide
theorem row_log_499 : RowLogBounds 499 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_499, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_499).1
  · simpa only [row_u_499, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_500).2.1

private theorem row_l_500 : (witnessRow 500).l = 97068530320256516364871997115189300715 := by decide
private theorem row_u_500 : (witnessRow 500).u = 97652107101090141103309817964661377878 := by decide
theorem row_log_500 : RowLogBounds 500 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_500, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_500).1
  · simpa only [row_u_500, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_501).2.1

private theorem row_l_501 : (witnessRow 501).l = 97652107101090141103309738638703244938 := by decide
private theorem row_u_501 : (witnessRow 501).u = 98238018185940907370453102248210266977 := by decide
theorem row_log_501 : RowLogBounds 501 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_501, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_501).1
  · simpa only [row_u_501, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_502).2.1

private theorem row_l_502 : (witnessRow 502).l = 98238018185940907370453022605265603787 := by decide
private theorem row_u_502 : (witnessRow 502).u = 98826268234098270538614714489299282807 := by decide
theorem row_log_502 : RowLogBounds 502 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_502, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_502).1
  · simpa only [row_u_502, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_503).2.1

private theorem row_l_503 : (witnessRow 503).l = 98826268234098270538614634528736013123 := by decide
private theorem row_u_503 : (witnessRow 503).u = 99416861904851685980107440201788061237 := by decide
theorem row_log_503 : RowLogBounds 503 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_503, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_503).1
  · simpa only [row_u_503, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_504).2.1

theorem block_062_all_rows (i : ℕ)
    (hlo : 496 ≤ i) (hhi : i < 504) : RowLogBounds i := by
  interval_cases i <;> first
    | exact row_log_496
    | exact row_log_497
    | exact row_log_498
    | exact row_log_499
    | exact row_log_500
    | exact row_log_501
    | exact row_log_502
    | exact row_log_503

#print axioms block_062_all_rows
end GPT6RealPanelLog
