import PanelLogBase
import RealNodePair_069
import RealNodePair_070
/-! Original 617-cell real log certificate: block 069, rows 552-559.
Each row value and both true endpoint inequalities are checked by Lean.
Python only generated the proof obligations; it is not trusted. -/
namespace GPT6RealPanelLog
open GPT6WitnessBridge FearlessGridWitness
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
private theorem row_l_552 : (witnessRow 552).l = 130612780347298397939743685272982784681 := by decide
private theorem row_u_552 : (witnessRow 552).u = 131323919154841205857623328738884002787 := by decide
theorem row_log_552 : RowLogBounds 552 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_552, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_552).1
  · simpa only [row_u_552, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_553).2.1

private theorem row_l_553 : (witnessRow 553).l = 131323919154841205857623225187891784635 := by decide
private theorem row_u_553 : (witnessRow 553).u = 132037634549452834664473258192520633275 := by decide
theorem row_log_553 : RowLogBounds 553 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_553, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_553).1
  · simpa only [row_u_553, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_554).2.1

private theorem row_l_554 : (witnessRow 554).l = 132037634549452834664473154265785136177 := by decide
private theorem row_u_554 : (witnessRow 554).u = 132753931190422739732606362324411116304 := by decide
theorem row_log_554 : RowLogBounds 554 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_554, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_554).1
  · simpa only [row_u_554, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_555).2.1

private theorem row_l_555 : (witnessRow 555).l = 132753931190422739732606258017846171424 := by decide
private theorem row_u_555 : (witnessRow 555).u = 133472813737040376434335426648462048067 := by decide
theorem row_log_555 : RowLogBounds 555 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_555, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_555).1
  · simpa only [row_u_555, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_556).2.1

private theorem row_l_556 : (witnessRow 556).l = 133472813737040376434335321946209069397 := by decide
private theorem row_u_556 : (witnessRow 556).u = 134194286848595200141973236678741594606 := by decide
theorem row_log_556 : RowLogBounds 556 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_556, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_556).1
  · simpa only [row_u_556, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_557).2.1

private theorem row_l_557 : (witnessRow 557).l = 134194286848595200141973131516071548203 := by decide
private theorem row_u_557 : (witnessRow 557).u = 134918355184376666227832577929987688373 := by decide
theorem row_log_557 : RowLogBounds 557 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_557, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_557).1
  · simpa only [row_u_557, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_558).2.1

private theorem row_l_558 : (witnessRow 558).l = 134918355184376666227832472049375823107 := by decide
private theorem row_u_558 : (witnessRow 558).u = 135645023403674230064226235919579310076 := by decide
theorem row_log_558 : RowLogBounds 558 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_558, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_558).1
  · simpa only [row_u_558, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_559).2.1

private theorem row_l_559 : (witnessRow 559).l = 135645023403674230064226128338574000160 := by decide
private theorem row_u_559 : (witnessRow 559).u = 136374296165777347023466996174829981352 := by decide
theorem row_log_559 : RowLogBounds 559 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_559, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_559).1
  · simpa only [row_u_559, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_560).2.1

theorem block_069_all_rows (i : ℕ)
    (hlo : 552 ≤ i) (hhi : i < 560) : RowLogBounds i := by
  interval_cases i <;> first
    | exact row_log_552
    | exact row_log_553
    | exact row_log_554
    | exact row_log_555
    | exact row_log_556
    | exact row_log_557
    | exact row_log_558
    | exact row_log_559

#print axioms block_069_all_rows
end GPT6RealPanelLog
