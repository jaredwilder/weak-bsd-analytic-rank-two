import PanelLogBase
import RealNodePair_041
import RealNodePair_042
/-! Original 617-cell real log certificate: block 041, rows 328-335.
Each row value and both true endpoint inequalities are checked by Lean.
Python only generated the proof obligations; it is not trusted. -/
namespace GPT6RealPanelLog
open GPT6WitnessBridge FearlessGridWitness
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
private theorem row_l_328 : (witnessRow 328).l = 27402486489917027796514173017064645272 := by decide
private theorem row_u_328 : (witnessRow 328).u = 27653883888319338867221511604764384157 := by decide
theorem row_log_328 : RowLogBounds 328 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_328, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_328).1
  · simpa only [row_u_328, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_329).2.1

private theorem row_l_329 : (witnessRow 329).l = 27653883888319338867221489613705353539 := by decide
private theorem row_u_329 : (witnessRow 329).u = 27906814192952467428835262394708250975 := by decide
theorem row_log_329 : RowLogBounds 329 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_329, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_329).1
  · simpa only [row_u_329, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_330).2.1

private theorem row_l_330 : (witnessRow 330).l = 27906814192952467428835240269761803256 := by decide
private theorem row_u_330 : (witnessRow 330).u = 28161282063105868853668232758333829934 := by decide
theorem row_log_330 : RowLogBounds 330 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_330, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_330).1
  · simpa only [row_u_330, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_331).2.1

private theorem row_l_331 : (witnessRow 331).l = 28161282063105868853668210499093630124 := by decide
private theorem row_u_331 : (witnessRow 331).u = 28417292158068998514033208209500756713 := by decide
theorem row_log_331 : RowLogBounds 331 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_331, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_331).1
  · simpa only [row_u_331, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_332).2.1

private theorem row_l_332 : (witnessRow 332).l = 28417292158068998514033185815560469850 := by decide
private theorem row_u_332 : (witnessRow 332).u = 28674849137131311782242974262068667028 := by decide
theorem row_log_332 : RowLogBounds 332 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_332, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_332).1
  · simpa only [row_u_332, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_333).2.1

private theorem row_l_333 : (witnessRow 333).l = 28674849137131311782242951733021957742 := by decide
private theorem row_u_333 : (witnessRow 333).u = 28933957659582264030610316429897196193 := by decide
theorem row_log_333 : RowLogBounds 333 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_333, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_333).1
  · simpa only [row_u_333, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_334).2.1

private theorem row_l_334 : (witnessRow 334).l = 28933957659582264030610293765337729503 := by decide
private theorem row_u_334 : (witnessRow 334).u = 29194622384711310631448020226845979897 := by decide
theorem row_log_334 : RowLogBounds 334 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_334, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_334).1
  · simpa only [row_u_334, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_335).2.1

private theorem row_l_335 : (witnessRow 335).l = 29194622384711310631447997426367420840 := by decide
private theorem row_u_335 : (witnessRow 335).u = 29456847971807906957068871166774653862 := by decide
theorem row_log_335 : RowLogBounds 335 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_335, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_335).1
  · simpa only [row_u_335, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_336).2.1

theorem block_041_all_rows (i : ℕ)
    (hlo : 328 ≤ i) (hhi : i < 336) : RowLogBounds i := by
  interval_cases i <;> first
    | exact row_log_328
    | exact row_log_329
    | exact row_log_330
    | exact row_log_331
    | exact row_log_332
    | exact row_log_333
    | exact row_log_334
    | exact row_log_335

#print axioms block_041_all_rows
end GPT6RealPanelLog
