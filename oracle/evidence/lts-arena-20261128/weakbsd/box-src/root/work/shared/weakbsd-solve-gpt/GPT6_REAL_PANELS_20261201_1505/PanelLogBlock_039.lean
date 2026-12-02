import PanelLogBase
import RealNodePair_039
import RealNodePair_040
/-! Original 617-cell real log certificate: block 039, rows 312-319.
Each row value and both true endpoint inequalities are checked by Lean.
Python only generated the proof obligations; it is not trusted. -/
namespace GPT6RealPanelLog
open GPT6WitnessBridge FearlessGridWitness
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
private theorem row_l_312 : (witnessRow 312).l = 23584801382675645621239162393822004707 := by decide
private theorem row_u_312 : (witnessRow 312).u = 23812305944750807471982381666796065809 := by decide
theorem row_log_312 : RowLogBounds 312 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_312, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_312).1
  · simpa only [row_u_312, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_313).2.1

private theorem row_l_313 : (witnessRow 313).l = 23812305944750807471982363829127227408 := by decide
private theorem row_u_313 : (witnessRow 313).u = 24041268864425500856627449164671405076 := by decide
theorem row_log_313 : RowLogBounds 313 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_313, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_313).1
  · simpa only [row_u_313, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_314).2.1

private theorem row_l_314 : (witnessRow 314).l = 24041268864425500856627430785213896935 := by decide
private theorem row_u_314 : (witnessRow 314).u = 24271694800989181147487168020369128473 := by decide
theorem row_log_314 : RowLogBounds 314 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_314, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_314).1
  · simpa only [row_u_314, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_315).2.1

private theorem row_l_315 : (witnessRow 315).l = 24271694800989181147487147933024426955 := by decide
private theorem row_u_315 : (witnessRow 315).u = 24503588413731303716874323734395746509 := by decide
theorem row_log_315 : RowLogBounds 315 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_315, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_315).1
  · simpa only [row_u_315, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_316).2.1

private theorem row_l_316 : (witnessRow 316).l = 24503588413731303716874303446896642089 := by decide
private theorem row_u_316 : (witnessRow 316).u = 24736954361941323937101701827704191082 := by decide
theorem row_log_316 : RowLogBounds 316 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_316, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_316).1
  · simpa only [row_u_316, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_317).2.1

private theorem row_l_317 : (witnessRow 317).l = 24736954361941323937101681411600025929 := by decide
private theorem row_u_317 : (witnessRow 317).u = 24971797304908697180482087814519085352 := by decide
theorem row_log_317 : RowLogBounds 317 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_317, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_317).1
  · simpa only [row_u_317, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_318).2.1

private theorem row_l_318 : (witnessRow 318).l = 24971797304908697180482067269403524475 := by decide
private theorem row_u_318 : (witnessRow 318).u = 25208121901922878819328267208700065012 := by decide
theorem row_log_318 : RowLogBounds 318 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_318, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_318).1
  · simpa only [row_u_318, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_319).2.1

private theorem row_l_319 : (witnessRow 319).l = 25208121901922878819328246534166773422 := by decide
private theorem row_u_319 : (witnessRow 319).u = 25445932812273324225953025524106765744 := by decide
theorem row_log_319 : RowLogBounds 319 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_319, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_319).1
  · simpa only [row_u_319, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_320).2.1

theorem block_039_all_rows (i : ℕ)
    (hlo : 312 ≤ i) (hhi : i < 320) : RowLogBounds i := by
  interval_cases i <;> first
    | exact row_log_312
    | exact row_log_313
    | exact row_log_314
    | exact row_log_315
    | exact row_log_316
    | exact row_log_317
    | exact row_log_318
    | exact row_log_319

#print axioms block_039_all_rows
end GPT6RealPanelLog
