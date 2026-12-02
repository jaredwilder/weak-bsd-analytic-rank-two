import PanelLogBase
import RealNodePair_072
import RealNodePair_073
/-! Original 617-cell real log certificate: block 072, rows 576-583.
Each row value and both true endpoint inequalities are checked by Lean.
Python only generated the proof obligations; it is not trusted. -/
namespace GPT6RealPanelLog
open GPT6WitnessBridge FearlessGridWitness
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
private theorem row_l_576 : (witnessRow 576).l = 148400680161178026885757925016217911209 := by decide
private theorem row_u_576 : (witnessRow 576).u = 149174943022262218897255726909116221907 := by decide
theorem row_log_576 : RowLogBounds 576 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_576, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_576).1
  · simpa only [row_u_576, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_577).2.1

private theorem row_l_577 : (witnessRow 577).l = 149174943022262218897255606659569508720 := by decide
private theorem row_u_577 : (witnessRow 577).u = 149951894293362160733230650465929386410 := by decide
theorem row_log_577 : RowLogBounds 577 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_577, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_577).1
  · simpa only [row_u_577, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_578).2.1

private theorem row_l_578 : (witnessRow 578).l = 149951894293362160733230529799211965794 := by decide
private theorem row_u_578 : (witnessRow 578).u = 150731538633767307765995601033615420365 := by decide
theorem row_log_578 : RowLogBounds 578 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_578, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_578).1
  · simpa only [row_u_578, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_579).2.1

private theorem row_l_579 : (witnessRow 579).l = 150731538633767307765995479949004918405 := by decide
private theorem row_u_579 : (witnessRow 579).u = 151513880702767115367863364126033958544 := by decide
theorem row_log_579 : RowLogBounds 579 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_579, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_579).1
  · simpa only [row_u_579, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_580).2.1

private theorem row_l_580 : (witnessRow 580).l = 151513880702767115367863242622808002511 := by decide
private theorem row_u_580 : (witnessRow 580).u = 152298925159651038911146725257044636926 := by decide
theorem row_log_580 : RowLogBounds 580 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_580, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_580).1
  · simpa only [row_u_580, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_581).2.1

private theorem row_l_581 : (witnessRow 581).l = 152298925159651038911146603334480852508 := by decide
private theorem row_u_581 : (witnessRow 581).u = 153086676663708533768158469940507091470 := by decide
theorem row_log_581 : RowLogBounds 581 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_581, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_581).1
  · simpa only [row_u_581, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_582).2.1

private theorem row_l_582 : (witnessRow 582).l = 153086676663708533768158347597883103145 := by decide
private theorem row_u_582 : (witnessRow 582).u = 153877139874229055311211383690280956952 := by decide
theorem row_log_582 : RowLogBounds 582 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_582, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_582).1
  · simpa only [row_u_582, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_583).2.1

private theorem row_l_583 : (witnessRow 583).l = 153877139874229055311211260926874374006 := by decide
private theorem row_u_583 : (witnessRow 583).u = 154670319450502058912618252020225869755 := by decide
theorem row_log_583 : RowLogBounds 583 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_583, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_583).1
  · simpa only [row_u_583, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_584).2.1

theorem block_072_all_rows (i : ℕ)
    (hlo : 576 ≤ i) (hhi : i < 584) : RowLogBounds i := by
  interval_cases i <;> first
    | exact row_log_576
    | exact row_log_577
    | exact row_log_578
    | exact row_log_579
    | exact row_log_580
    | exact row_log_581
    | exact row_log_582
    | exact row_log_583

#print axioms block_072_all_rows
end GPT6RealPanelLog
