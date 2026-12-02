import PanelLogBase
import RealNodePair_063
import RealNodePair_064
/-! Original 617-cell real log certificate: block 063, rows 504-511.
Each row value and both true endpoint inequalities are checked by Lean.
Python only generated the proof obligations; it is not trusted. -/
namespace GPT6RealPanelLog
open GPT6WitnessBridge FearlessGridWitness
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
private theorem row_l_504 : (witnessRow 504).l = 99416861904851685980107359922974107922 := by decide
private theorem row_u_504 : (witnessRow 504).u = 100009803857490609067244064899536238120 := by decide
theorem row_log_504 : RowLogBounds 504 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_504, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_504).1
  · simpa only [row_u_504, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_505).2.1

private theorem row_l_505 : (witnessRow 505).l = 100009803857490609067243984301839524065 := by decide
private theorem row_u_505 : (witnessRow 505).u = 100605098751304495172337374096403448460 := by decide
theorem row_log_505 : RowLogBounds 505 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_505, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_505).1
  · simpa only [row_u_505, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_506).2.1

private theorem row_l_506 : (witnessRow 506).l = 100605098751304495172337293179191897415 := by decide
private theorem row_u_506 : (witnessRow 506).u = 101202751245582799667700153306249328098 := by decide
theorem row_log_506 : RowLogBounds 506 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_506, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_506).1
  · simpa only [row_u_506, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_507).2.1

private theorem row_l_507 : (witnessRow 507).l = 101202751245582799667700072068890862943 := by decide
private theorem row_u_507 : (witnessRow 507).u = 101802765999614977925645188042933512929 := by decide
theorem row_log_507 : RowLogBounds 507 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_507, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_507).1
  · simpa only [row_u_507, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_508).2.1

private theorem row_l_508 : (witnessRow 508).l = 101802765999614977925645106484796056533 := by decide
private theorem row_u_508 : (witnessRow 508).u = 102405147672690485318485263820315637913 := by decide
theorem row_log_508 : RowLogBounds 508 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_508, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_508).1
  · simpa only [row_u_508, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_509).2.1

private theorem row_l_509 : (witnessRow 509).l = 102405147672690485318485181940767114060 := by decide
private theorem row_u_509 : (witnessRow 509).u = 103009900924098777218533166152255338932 := by decide
theorem row_log_509 : RowLogBounds 509 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_509, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_509).1
  · simpa only [row_u_509, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_510).2.1

private theorem row_l_510 : (witnessRow 510).l = 103009900924098777218533083950663670472 := by decide
private theorem row_u_510 : (witnessRow 510).u = 103617030413129308998101680552612251864 := by decide
theorem row_log_510 : RowLogBounds 510 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_510, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_510).1
  · simpa only [row_u_510, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_511).2.1

private theorem row_l_511 : (witnessRow 511).l = 103617030413129308998101598028345361662 := by decide
private theorem row_u_511 : (witnessRow 511).u = 104226540799071536029503592535246011654 := by decide
theorem row_log_511 : RowLogBounds 511 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_511, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_511).1
  · simpa only [row_u_511, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_512).2.1

theorem block_063_all_rows (i : ℕ)
    (hlo : 504 ≤ i) (hhi : i < 512) : RowLogBounds i := by
  interval_cases i <;> first
    | exact row_log_504
    | exact row_log_505
    | exact row_log_506
    | exact row_log_507
    | exact row_log_508
    | exact row_log_509
    | exact row_log_510
    | exact row_log_511

#print axioms block_063_all_rows
end GPT6RealPanelLog
