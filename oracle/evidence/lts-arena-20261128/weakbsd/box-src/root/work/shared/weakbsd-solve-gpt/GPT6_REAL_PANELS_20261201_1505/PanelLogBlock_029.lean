import PanelLogBase
import RealNodePair_029
import RealNodePair_030
/-! Original 617-cell real log certificate: block 029, rows 232-239.
Each row value and both true endpoint inequalities are checked by Lean.
Python only generated the proof obligations; it is not trusted. -/
namespace GPT6RealPanelLog
open GPT6WitnessBridge FearlessGridWitness
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
private theorem row_l_232 : (witnessRow 232).l = 9696888364977095383543248011512373101 := by decide
private theorem row_u_232 : (witnessRow 232).u = 9822820416925140815562254819218654550 := by decide
theorem row_log_232 : RowLogBounds 232 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_232, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_232).1
  · simpa only [row_u_232, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_233).2.1

private theorem row_l_233 : (witnessRow 233).l = 9822820416925140815562247466043152197 := by decide
private theorem row_u_233 : (witnessRow 233).u = 9949838083316287996460279066027782139 := by decide
theorem row_log_233 : RowLogBounds 233 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_233, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_233).1
  · simpa only [row_u_233, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_234).2.1

private theorem row_l_234 : (witnessRow 234).l = 9949838083316287996460271649599423791 := by decide
private theorem row_u_234 : (witnessRow 234).u = 10077946023439992298550113555992949638 := by decide
theorem row_log_234 : RowLogBounds 234 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_234, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_234).1
  · simpa only [row_u_234, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_235).2.1

private theorem row_l_235 : (witnessRow 235).l = 10077946023439992298550106076040700838 := by decide
private theorem row_u_235 : (witnessRow 235).u = 10207148896585709094144543802973794664 := by decide
theorem row_log_235 : RowLogBounds 235 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_235, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_235).1
  · simpa only [row_u_235, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_236).2.1

private theorem row_l_236 : (witnessRow 236).l = 10207148896585709094144536259225866567 := by decide
private theorem row_u_236 : (witnessRow 236).u = 10337451362042893755556355320829965541 := by decide
theorem row_log_236 : RowLogBounds 236 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_236, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_236).1
  · simpa only [row_u_236, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_237).2.1

private theorem row_l_237 : (witnessRow 237).l = 10337451362042893755556347713010284229 := by decide
private theorem row_u_237 : (witnessRow 237).u = 10468858079101001655098333623421171051 := by decide
theorem row_log_237 : RowLogBounds 237 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_237, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_237).1
  · simpa only [row_u_237, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_238).2.1

private theorem row_l_238 : (witnessRow 238).l = 10468858079101001655098325951230981880 := by decide
private theorem row_u_238 : (witnessRow 238).u = 10601373707049488165083264224607436473 := by decide
theorem row_log_238 : RowLogBounds 238 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_238, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_238).1
  · simpa only [row_u_238, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_239).2.1

private theorem row_l_239 : (witnessRow 239).l = 10601373707049488165083256487635600418 := by decide
private theorem row_u_239 : (witnessRow 239).u = 10735002905177808657823932638250348868 := by decide
theorem row_log_239 : RowLogBounds 239 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_239, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_239).1
  · simpa only [row_u_239, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_240).2.1

theorem block_029_all_rows (i : ℕ)
    (hlo : 232 ≤ i) (hhi : i < 240) : RowLogBounds i := by
  interval_cases i <;> first
    | exact row_log_232
    | exact row_log_233
    | exact row_log_234
    | exact row_log_235
    | exact row_log_236
    | exact row_log_237
    | exact row_log_238
    | exact row_log_239

#print axioms block_029_all_rows
end GPT6RealPanelLog
