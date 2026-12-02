import PanelLogBase
import RealNodePair_064
import RealNodePair_065
/-! Original 617-cell real log certificate: block 064, rows 512-519.
Each row value and both true endpoint inequalities are checked by Lean.
Python only generated the proof obligations; it is not trusted. -/
namespace GPT6RealPanelLog
open GPT6WitnessBridge FearlessGridWitness
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
private theorem row_l_512 : (witnessRow 512).l = 104226540799071536029503509687671821351 := by decide
private theorem row_u_512 : (witnessRow 512).u = 104838436741214913685051687614016254198 := by decide
theorem row_log_512 : RowLogBounds 512 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_512, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_512).1
  · simpa only [row_u_512, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_513).2.1

private theorem row_l_513 : (witnessRow 513).l = 104838436741214913685051604442502673627 := by decide
private theorem row_u_513 : (witnessRow 513).u = 105452722898848897337058751302782615375 := by decide
theorem row_log_513 : RowLogBounds 513 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_513, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_513).1
  · simpa only [row_u_513, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_514).2.1

private theorem row_l_514 : (witnessRow 514).l = 105452722898848897337058667806697469065 := by decide
private theorem row_u_514 : (witnessRow 514).u = 106069403931262942357837569115404732311 := by decide
theorem row_log_514 : RowLogBounds 514 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_514, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_514).1
  · simpa only [row_u_514, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_515).2.1

private theorem row_l_515 : (witnessRow 515).l = 106069403931262942357837485294115278878 := by decide
private theorem row_u_515 : (witnessRow 515).u = 106688484497746504119700926565742249701 := by decide
theorem row_log_515 : RowLogBounds 515 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_515, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_515).1
  · simpa only [row_u_515, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_516).2.1

private theorem row_l_516 : (witnessRow 516).l = 106688484497746504119700842418612290393 := by decide
private theorem row_u_516 : (witnessRow 516).u = 107309969257589037994961609167654861714 := by decide
theorem row_log_516 : RowLogBounds 516 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_516, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_516).1
  · simpa only [row_u_516, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_517).2.1

private theorem row_l_517 : (witnessRow 517).l = 107309969257589037994961524694028618926 := by decide
private theorem row_u_517 : (witnessRow 517).u = 107933862870079999355932402435002536195 := by decide
theorem row_log_517 : RowLogBounds 517 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_517, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_517).1
  · simpa only [row_u_517, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_518).2.1

private theorem row_l_518 : (witnessRow 518).l = 107933862870079999355932317634120942232 := by decide
private theorem row_u_518 : (witnessRow 518).u = 108560169994508843574926091881646675877 := by decide
theorem row_log_518 : RowLogBounds 518 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_518, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_518).1
  · simpa only [row_u_518, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_519).2.1

private theorem row_l_519 : (witnessRow 519).l = 108560169994508843574926006752240562530 := by decide
private theorem row_u_519 : (witnessRow 519).u = 109188895290165026024255463021455731977 := by decide
theorem row_log_519 : RowLogBounds 519 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_519, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_519).1
  · simpa only [row_u_519, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_520).2.1

theorem block_064_all_rows (i : ℕ)
    (hlo : 512 ≤ i) (hhi : i < 520) : RowLogBounds i := by
  interval_cases i <;> first
    | exact row_log_512
    | exact row_log_513
    | exact row_log_514
    | exact row_log_515
    | exact row_log_516
    | exact row_log_517
    | exact row_log_518
    | exact row_log_519

#print axioms block_064_all_rows
end GPT6RealPanelLog
