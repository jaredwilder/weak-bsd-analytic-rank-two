import PanelLogBase
import RealNodePair_001
import RealNodePair_002
/-! Original 617-cell real log certificate: block 001, rows 8-15.
Each row value and both true endpoint inequalities are checked by Lean.
Python only generated the proof obligations; it is not trusted. -/
namespace GPT6RealPanelLog
open GPT6WitnessBridge FearlessGridWitness
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
private theorem row_l_008 : (witnessRow 8).l = 397592700191770691030516022235528 := by decide
private theorem row_u_008 : (witnessRow 8).u = 566103668827736003439933945722072 := by decide
theorem row_log_008 : RowLogBounds 8 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_008, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_008).1
  · simpa only [row_u_008, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_009).2.1

private theorem row_l_009 : (witnessRow 9).l = 566103668827736003439933945722070 := by decide
private theorem row_u_009 : (witnessRow 9).u = 776548242562052130918976605928767 := by decide
theorem row_log_009 : RowLogBounds 9 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_009, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_009).1
  · simpa only [row_u_009, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_010).2.1

private theorem row_l_010 : (witnessRow 10).l = 776548242562052130918976605928766 := by decide
private theorem row_u_010 : (witnessRow 10).u = 1033585710850091386253157862491189 := by decide
theorem row_log_010 : RowLogBounds 10 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_010, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_010).1
  · simpa only [row_u_010, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_011).2.1

private theorem row_l_011 : (witnessRow 11).l = 1033585710850091386253157862491188 := by decide
private theorem row_u_011 : (witnessRow 11).u = 1341875363147226082227991575044909 := by decide
theorem row_log_011 : RowLogBounds 11 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_011, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_011).1
  · simpa only [row_u_011, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_012).2.1

private theorem row_l_012 : (witnessRow 12).l = 1341875363147226082227991575044908 := by decide
private theorem row_u_012 : (witnessRow 12).u = 1706076488908828531628991603225501 := by decide
theorem row_log_012 : RowLogBounds 12 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_012, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_012).1
  · simpa only [row_u_012, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_013).2.1

private theorem row_l_013 : (witnessRow 13).l = 1706076488908828531628991603225500 := by decide
private theorem row_u_013 : (witnessRow 13).u = 2130848377590271047241671806668536 := by decide
theorem row_log_013 : RowLogBounds 13 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_013, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_013).1
  · simpa only [row_u_013, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_014).2.1

private theorem row_l_014 : (witnessRow 14).l = 2130848377590271047241671806668535 := by decide
private theorem row_u_014 : (witnessRow 14).u = 2620850318646925941851546045009588 := by decide
theorem row_log_014 : RowLogBounds 14 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_014, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_014).1
  · simpa only [row_u_014, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_015).2.1

private theorem row_l_015 : (witnessRow 15).l = 2620850318646925941851546045009587 := by decide
private theorem row_u_015 : (witnessRow 15).u = 3180741601534165528244128177884229 := by decide
theorem row_log_015 : RowLogBounds 15 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_015, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_015).1
  · simpa only [row_u_015, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_016).2.1

theorem block_001_all_rows (i : ℕ)
    (hlo : 8 ≤ i) (hhi : i < 16) : RowLogBounds i := by
  interval_cases i <;> first
    | exact row_log_008
    | exact row_log_009
    | exact row_log_010
    | exact row_log_011
    | exact row_log_012
    | exact row_log_013
    | exact row_log_014
    | exact row_log_015

#print axioms block_001_all_rows
end GPT6RealPanelLog
