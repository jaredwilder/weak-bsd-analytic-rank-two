import PanelLogBase
import RealNodePair_003
import RealNodePair_004
/-! Original 617-cell real log certificate: block 003, rows 24-31.
Each row value and both true endpoint inequalities are checked by Lean.
Python only generated the proof obligations; it is not trusted. -/
namespace GPT6RealPanelLog
open GPT6WitnessBridge FearlessGridWitness
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
private theorem row_l_024 : (witnessRow 24).l = 10735002905177808657823932600358959 := by decide
private theorem row_u_024 : (witnessRow 24).u = 12133566290032064545609009467636983 := by decide
theorem row_log_024 : RowLogBounds 24 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_024, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_024).1
  · simpa only [row_u_024, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_025).2.1

private theorem row_l_025 : (witnessRow 25).l = 12133566290032064545609009467634674 := by decide
private theorem row_u_025 : (witnessRow 25).u = 13648611911270628253031932825804043 := by decide
theorem row_log_025 : RowLogBounds 25 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_025, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_025).1
  · simpa only [row_u_025, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_026).2.1

private theorem row_l_026 : (witnessRow 26).l = 13648611911270628253031932825788210 := by decide
private theorem row_u_026 : (witnessRow 26).u = 15284799058348872092878216534496199 := by decide
theorem row_log_026 : RowLogBounds 26 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_026, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_026).1
  · simpa only [row_u_026, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_027).2.1

private theorem row_l_027 : (witnessRow 27).l = 15284799058348872092878216534395756 := by decide
private theorem row_u_027 : (witnessRow 27).u = 17046787020722168377933374453350104 := by decide
theorem row_log_027 : RowLogBounds 27 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_027, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_027).1
  · simpa only [row_u_027, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_028).2.1

private theorem row_l_028 : (witnessRow 28).l = 17046787020722168377933374452757539 := by decide
private theorem row_u_028 : (witnessRow 28).u = 18939235087845889420982920442007474 := by decide
theorem row_log_028 : RowLogBounds 28 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_028, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_028).1
  · simpa only [row_u_028, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_029).2.1

private theorem row_l_029 : (witnessRow 29).l = 18939235087845889420982920438740661 := by decide
private theorem row_u_029 : (witnessRow 29).u = 20966802549175407534812368360136519 := by decide
theorem row_log_029 : RowLogBounds 29 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_029, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_029).1
  · simpa only [row_u_029, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_030).2.1

private theorem row_l_030 : (witnessRow 30).l = 20966802549175407534812368343232084 := by decide
private theorem row_u_030 : (witnessRow 30).u = 23134148694166095032207232067535847 := by decide
theorem row_log_030 : RowLogBounds 30 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_030, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_030).1
  · simpa only [row_u_030, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_031).2.1

private theorem row_l_031 : (witnessRow 31).l = 23134148694166095032207231985102592 := by decide
private theorem row_u_031 : (witnessRow 31).u = 25445932812273324225953025424609342 := by decide
theorem row_log_031 : RowLogBounds 31 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_031, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_031).1
  · simpa only [row_u_031, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_032).2.1

theorem block_003_all_rows (i : ℕ)
    (hlo : 24 ≤ i) (hhi : i < 32) : RowLogBounds i := by
  interval_cases i <;> first
    | exact row_log_024
    | exact row_log_025
    | exact row_log_026
    | exact row_log_027
    | exact row_log_028
    | exact row_log_029
    | exact row_log_030
    | exact row_log_031

#print axioms block_003_all_rows
end GPT6RealPanelLog
