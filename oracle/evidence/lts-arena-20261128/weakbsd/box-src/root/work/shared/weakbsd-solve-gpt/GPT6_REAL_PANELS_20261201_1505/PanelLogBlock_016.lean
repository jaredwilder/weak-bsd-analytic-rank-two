import PanelLogBase
import RealNodePair_016
import RealNodePair_017
/-! Original 617-cell real log certificate: block 016, rows 128-135.
Each row value and both true endpoint inequalities are checked by Lean.
Python only generated the proof obligations; it is not trusted. -/
namespace GPT6RealPanelLog
open GPT6WitnessBridge FearlessGridWitness
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
private theorem row_l_128 : (witnessRow 128).l = 1628539699985492750460992522899421240 := by decide
private theorem row_u_128 : (witnessRow 128).u = 1667007570277289126870326976677564456 := by decide
theorem row_log_128 : RowLogBounds 128 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_128, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_128).1
  · simpa only [row_u_128, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_129).2.1

private theorem row_l_129 : (witnessRow 129).l = 1667007570277289126870325849707142948 := by decide
private theorem row_u_129 : (witnessRow 129).u = 1706076488908828531628991608783627533 := by decide
theorem row_log_129 : RowLogBounds 129 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_129, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_129).1
  · simpa only [row_u_129, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_130).2.1

private theorem row_l_130 : (witnessRow 130).l = 1706076488908828531628990464273021363 := by decide
private theorem row_u_130 : (witnessRow 130).u = 1745751115169566337049773042642973585 := by decide
theorem row_log_130 : RowLogBounds 130 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_130, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_130).1
  · simpa only [row_u_130, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_131).2.1

private theorem row_l_131 : (witnessRow 131).l = 1745751115169566337049771880456455934 := by decide
private theorem row_u_131 : (witnessRow 131).u = 1786036108348957915445456792115242196 := by decide
theorem row_log_131 : RowLogBounds 131 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_131, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_131).1
  · simpa only [row_u_131, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_132).2.1

private theorem row_l_132 : (witnessRow 132).l = 1786036108348957915445455612115732302 := by decide
private theorem row_u_132 : (witnessRow 132).u = 1826936127736458639128828371060092237 := by decide
theorem row_log_132 : RowLogBounds 132 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_132, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_132).1
  · simpa only [row_u_132, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_133).2.1

private theorem row_l_133 : (witnessRow 133).l = 1826936127736458639128827173103296914 := by decide
private theorem row_u_133 : (witnessRow 133).u = 1868455832621523880412673293337284035 := by decide
theorem row_log_133 : RowLogBounds 133 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_133, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_133).1
  · simpa only [row_u_133, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_134).2.1

private theorem row_l_134 : (witnessRow 134).l = 1868455832621523880412672077242942852 := by decide
private theorem row_u_134 : (witnessRow 134).u = 1910599882293609011609777072807081770 := by decide
theorem row_log_134 : RowLogBounds 134 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_134, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_134).1
  · simpa only [row_u_134, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_135).2.1

private theorem row_l_135 : (witnessRow 135).l = 1910599882293609011609775838226288656 := by decide
private theorem row_u_135 : (witnessRow 135).u = 1953372936042169405032925223332102855 := by decide
theorem row_log_135 : RowLogBounds 135 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_135, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_135).1
  · simpa only [row_u_135, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_136).2.1

theorem block_016_all_rows (i : ℕ)
    (hlo : 128 ≤ i) (hhi : i < 136) : RowLogBounds i := by
  interval_cases i <;> first
    | exact row_log_128
    | exact row_log_129
    | exact row_log_130
    | exact row_log_131
    | exact row_log_132
    | exact row_log_133
    | exact row_log_134
    | exact row_log_135

#print axioms block_016_all_rows
end GPT6RealPanelLog
