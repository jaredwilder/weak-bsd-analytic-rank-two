import PanelLogBase
import RealNodePair_027
import RealNodePair_028
/-! Original 617-cell real log certificate: block 027, rows 216-223.
Each row value and both true endpoint inequalities are checked by Lean.
Python only generated the proof obligations; it is not trusted. -/
namespace GPT6RealPanelLog
open GPT6WitnessBridge FearlessGridWitness
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
private theorem row_l_216 : (witnessRow 216).l = 7825817117874622511553640577027115840 := by decide
private theorem row_u_216 : (witnessRow 216).u = 7935013002098970596047080630031361514 := by decide
theorem row_log_216 : RowLogBounds 216 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_216, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_216).1
  · simpa only [row_u_216, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_217).2.1

private theorem row_l_217 : (witnessRow 217).l = 7935013002098970596047074252060114005 := by decide
private theorem row_u_217 : (witnessRow 217).u = 8045219952135134472414970871254294574 := by decide
theorem row_log_217 : RowLogBounds 217 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_217, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_217).1
  · simpa only [row_u_217, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_218).2.1

private theorem row_l_218 : (witnessRow 218).l = 8045219952135134472414964434364456947 := by decide
private theorem row_u_218 : (witnessRow 218).u = 8156442627272569512970103133879098045 := by decide
theorem row_log_218 : RowLogBounds 218 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_218, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_218).1
  · simpa only [row_u_218, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_219).2.1

private theorem row_l_219 : (witnessRow 219).l = 8156442627272569512970096637799780121 := by decide
private theorem row_u_219 : (witnessRow 219).u = 8268685686800731090025262931765407393 := by decide
theorem row_log_219 : RowLogBounds 219 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_219, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_219).1
  · simpa only [row_u_219, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_220).2.1

private theorem row_l_220 : (witnessRow 220).l = 8268685686800731090025256376225719160 := by decide
private theorem row_u_220 : (witnessRow 220).u = 8381953790009074575893235778772858249 := by decide
theorem row_log_220 : RowLogBounds 220 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_220, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_220).1
  · simpa only [row_u_220, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_221).2.1

private theorem row_l_221 : (witnessRow 221).l = 8381953790009074575893229163501909686 := by decide
private theorem row_u_221 : (witnessRow 221).u = 8496251596187055342886807188761086240 := by decide
theorem row_log_221 : RowLogBounds 221 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_221, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_221).1
  · simpa only [row_u_221, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_222).2.1

private theorem row_l_222 : (witnessRow 222).l = 8496251596187055342886800513487987168 := by decide
private theorem row_u_222 : (witnessRow 222).u = 8611583764624128763318762675589726820 := by decide
theorem row_log_222 : RowLogBounds 222 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_222, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_222).1
  · simpa only [row_u_222, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_223).2.1

private theorem row_l_223 : (witnessRow 223).l = 8611583764624128763318755940043587229 := by decide
private theorem row_u_223 : (witnessRow 223).u = 8727954954609750209501887753118415625 := by decide
theorem row_log_223 : RowLogBounds 223 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_223, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_223).1
  · simpa only [row_u_223, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_224).2.1

theorem block_027_all_rows (i : ℕ)
    (hlo : 216 ≤ i) (hhi : i < 224) : RowLogBounds i := by
  interval_cases i <;> first
    | exact row_log_216
    | exact row_log_217
    | exact row_log_218
    | exact row_log_219
    | exact row_log_220
    | exact row_log_221
    | exact row_log_222
    | exact row_log_223

#print axioms block_027_all_rows
end GPT6RealPanelLog
