import PanelLogBase
import RealNodePair_055
import RealNodePair_056
/-! Original 617-cell real log certificate: block 055, rows 440-447.
Each row value and both true endpoint inequalities are checked by Lean.
Python only generated the proof obligations; it is not trusted. -/
namespace GPT6RealPanelLog
open GPT6WitnessBridge FearlessGridWitness
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
private theorem row_l_440 : (witnessRow 440).l = 66149485494405848720202051009805757159 := by decide
private theorem row_u_440 : (witnessRow 440).u = 66601530533914313068704789036102106933 := by decide
theorem row_log_440 : RowLogBounds 440 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_440, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_440).1
  · simpa only [row_u_440, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_441).2.1

private theorem row_l_441 : (witnessRow 441).l = 66601530533914313068704736353130449838 := by decide
private theorem row_u_441 : (witnessRow 441).u = 67055630320072596607145886230182869657 := by decide
theorem row_log_441 : RowLogBounds 441 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_441, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_441).1
  · simpa only [row_u_441, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_442).2.1

private theorem row_l_442 : (witnessRow 442).l = 67055630320072596607145833308015279588 := by decide
private theorem row_u_442 : (witnessRow 442).u = 67511789512170154707838180550225186767 := by decide
theorem row_log_442 : RowLogBounds 442 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_442, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_442).1
  · simpa only [row_u_442, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_443).2.1

private theorem row_l_443 : (witnessRow 443).l = 67511789512170154707838127388319873408 := by decide
private theorem row_u_443 : (witnessRow 443).u = 67970012769496442743094457510088693603 := by decide
theorem row_log_443 : RowLogBounds 443 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_443, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_443).1
  · simpa only [row_u_443, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_444).2.1

private theorem row_l_444 : (witnessRow 444).l = 67970012769496442743094404107903802270 := by decide
private theorem row_u_444 : (witnessRow 444).u = 68430304751340916085227502623633026909 := by decide
theorem row_log_444 : RowLogBounds 444 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_444, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_444).1
  · simpa only [row_u_444, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_445).2.1

private theorem row_l_445 : (witnessRow 445).l = 68430304751340916085227448980626276514 := by decide
private theorem row_u_445 : (witnessRow 445).u = 68892670116993030106550101404717829763 := by decide
theorem row_log_445 : RowLogBounds 445 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_445, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_445).1
  · simpa only [row_u_445, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_446).2.1

private theorem row_l_446 : (witnessRow 446).l = 68892670116993030106550047520344329085 := by decide
private theorem row_u_446 : (witnessRow 446).u = 69357113525742240179375039367202781328 := by decide
theorem row_log_446 : RowLogBounds 446 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_446, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_446).1
  · simpa only [row_u_446, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_447).2.1

private theorem row_l_447 : (witnessRow 447).l = 69357113525742240179374985240902858711 := by decide
private theorem row_u_447 : (witnessRow 447).u = 69823639636878001676015102024947768644 := by decide
theorem row_log_447 : RowLogBounds 447 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_447, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_447).1
  · simpa only [row_u_447, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_448).2.1

theorem block_055_all_rows (i : ℕ)
    (hlo : 440 ≤ i) (hhi : i < 448) : RowLogBounds i := by
  interval_cases i <;> first
    | exact row_log_440
    | exact row_log_441
    | exact row_log_442
    | exact row_log_443
    | exact row_log_444
    | exact row_log_445
    | exact row_log_446
    | exact row_log_447

#print axioms block_055_all_rows
end GPT6RealPanelLog
