import PanelLogBase
import RealNodePair_070
import RealNodePair_071
/-! Original 617-cell real log certificate: block 070, rows 560-567.
Each row value and both true endpoint inequalities are checked by Lean.
Python only generated the proof obligations; it is not trusted. -/
namespace GPT6RealPanelLog
open GPT6WitnessBridge FearlessGridWitness
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
private theorem row_l_560 : (witnessRow 560).l = 136374296165777347023466883306017320748 := by decide
private theorem row_u_560 : (witnessRow 560).u = 137106178129975472477867644169353151515 := by decide
theorem row_log_560 : RowLogBounds 560 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_560, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_560).1
  · simpa only [row_u_560, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_561).2.1

private theorem row_l_561 : (witnessRow 561).l = 137106178129975472477867530496294958570 := by decide
private theorem row_u_561 : (witnessRow 561).u = 137840673955558061799740965437110849097 := by decide
theorem row_log_561 : RowLogBounds 561 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_561, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_561).1
  · simpa only [row_u_561, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_562).2.1

private theorem row_l_562 : (witnessRow 562).l = 137840673955558061799740851358439925021 := by decide
private theorem row_u_562 : (witnessRow 562).u = 138577788301814570361399745493987246921 := by decide
theorem row_log_562 : RowLogBounds 562 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_562, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_562).1
  · simpa only [row_u_562, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_563).2.1

private theorem row_l_563 : (witnessRow 563).l = 138577788301814570361399631008981217836 := by decide
private theorem row_u_563 : (witnessRow 563).u = 139317525828034453535156769853841979845 := by decide
theorem row_log_563 : RowLogBounds 563 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_563, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_563).1
  · simpa only [row_u_563, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_564).2.1

private theorem row_l_564 : (witnessRow 564).l = 139317525828034453535156654961778472982 := by decide
private theorem row_u_564 : (witnessRow 564).u = 140059891193507166693324824030534683809 := by decide
theorem row_log_564 : RowLogBounds 564 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_564, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_564).1
  · simpa only [row_u_564, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_565).2.1

private theorem row_l_565 : (witnessRow 565).l = 140059891193507166693324708730691325257 := by decide
private theorem row_u_565 : (witnessRow 565).u = 140804889057522165208216693537924994748 := by decide
theorem row_log_565 : RowLogBounds 565 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_565, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_565).1
  · simpa only [row_u_565, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_566).2.1

private theorem row_l_566 : (witnessRow 566).l = 140804889057522165208216577829579410626 := by decide
private theorem row_u_566 : (witnessRow 566).u = 141552524079368904452145163889872547490 := by decide
theorem row_log_566 : RowLogBounds 566 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_566, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_566).1
  · simpa only [row_u_566, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_567).2.1

private theorem row_l_567 : (witnessRow 567).l = 141552524079368904452145047772302365024 := by decide
private theorem row_u_567 : (witnessRow 567).u = 142302800918336839797423020600236977979 := by decide
theorem row_log_567 : RowLogBounds 567 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_567, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_567).1
  · simpa only [row_u_567, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_568).2.1

theorem block_070_all_rows (i : ℕ)
    (hlo : 560 ≤ i) (hhi : i < 568) : RowLogBounds i := by
  interval_cases i <;> first
    | exact row_log_560
    | exact row_log_561
    | exact row_log_562
    | exact row_log_563
    | exact row_log_564
    | exact row_log_565
    | exact row_log_566
    | exact row_log_567

#print axioms block_070_all_rows
end GPT6RealPanelLog
