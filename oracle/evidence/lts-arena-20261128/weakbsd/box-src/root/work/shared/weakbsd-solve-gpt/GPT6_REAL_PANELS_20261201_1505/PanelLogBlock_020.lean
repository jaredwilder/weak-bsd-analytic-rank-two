import PanelLogBase
import RealNodePair_020
import RealNodePair_021
/-! Original 617-cell real log certificate: block 020, rows 160-167.
Each row value and both true endpoint inequalities are checked by Lean.
Python only generated the proof obligations; it is not trusted. -/
namespace GPT6RealPanelLog
open GPT6WitnessBridge FearlessGridWitness
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
private theorem row_l_160 : (witnessRow 160).l = 3180741601534165528244125877514848204 := by decide
private theorem row_u_160 : (witnessRow 160).u = 3240754026267603478973677620333653225 := by decide
theorem row_log_160 : RowLogBounds 160 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_160, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_160).1
  · simpa only [row_u_160, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_161).2.1

private theorem row_l_161 : (witnessRow 161).l = 3240754026267603478973675279753153780 := by decide
private theorem row_u_161 : (witnessRow 161).u = 3301516596603356372061694782959400508 := by decide
theorem row_log_161 : RowLogBounds 161 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_161, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_161).1
  · simpa only [row_u_161, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_162).2.1

private theorem row_l_162 : (witnessRow 162).l = 3301516596603356372061692413213070002 := by decide
private theorem row_u_162 : (witnessRow 162).u = 3363033971830879579820965190846987544 := by decide
theorem row_log_162 : RowLogBounds 162 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_162, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_162).1
  · simpa only [row_u_162, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_163).2.1

private theorem row_l_163 : (witnessRow 163).l = 3363033971830879579820962791754231184 := by decide
private theorem row_u_163 : (witnessRow 163).u = 3425310811239628474564274357856049967 := by decide
theorem row_log_163 : RowLogBounds 163 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_163, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_163).1
  · simpa only [row_u_163, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_164).2.1

private theorem row_l_164 : (witnessRow 164).l = 3425310811239628474564271929236263735 := by decide
private theorem row_u_164 : (witnessRow 164).u = 3488351774119058428604407797846223509 := by decide
theorem row_log_164 : RowLogBounds 164 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_164, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_164).1
  · simpa only [row_u_164, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_165).2.1

private theorem row_l_165 : (witnessRow 165).l = 3488351774119058428604405339518742017 := by decide
private theorem row_u_165 : (witnessRow 165).u = 3552161519758624814254151024677144760 := by decide
theorem row_log_165 : RowLogBounds 165 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_165, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_165).1
  · simpa only [row_u_165, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_166).2.1

private theorem row_l_166 : (witnessRow 166).l = 3552161519758624814254148536460924887 := by decide
private theorem row_u_166 : (witnessRow 166).u = 3616744707447783003826289552208455759 := by decide
theorem row_log_166 : RowLogBounds 166 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_166, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_166).1
  · simpa only [row_u_166, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_167).2.1

private theorem row_l_167 : (witnessRow 167).l = 3616744707447783003826287033920301788 := by decide
private theorem row_u_167 : (witnessRow 167).u = 3682105996475988369633608894299828854 := by decide
theorem row_log_167 : RowLogBounds 167 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_167, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_167).1
  · simpa only [row_u_167, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_168).2.1

theorem block_020_all_rows (i : ℕ)
    (hlo : 160 ≤ i) (hhi : i < 168) : RowLogBounds i := by
  interval_cases i <;> first
    | exact row_log_160
    | exact row_log_161
    | exact row_log_162
    | exact row_log_163
    | exact row_log_164
    | exact row_log_165
    | exact row_log_166
    | exact row_log_167

#print axioms block_020_all_rows
end GPT6RealPanelLog
