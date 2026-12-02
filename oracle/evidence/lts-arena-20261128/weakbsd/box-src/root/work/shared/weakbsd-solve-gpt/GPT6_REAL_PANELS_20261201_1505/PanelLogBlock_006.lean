import PanelLogBase
import RealNodePair_006
import RealNodePair_007
/-! Original 617-cell real log certificate: block 006, rows 48-55.
Each row value and both true endpoint inequalities are checked by Lean.
Python only generated the proof obligations; it is not trusted. -/
namespace GPT6RealPanelLog
open GPT6WitnessBridge FearlessGridWitness
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
private theorem row_l_048 : (witnessRow 48).l = 85880023241422469262591409044563100 := by decide
private theorem row_u_048 : (witnessRow 48).u = 91360124189182871150486678974129696 := by decide
theorem row_log_048 : RowLogBounds 48 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_048, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_048).1
  · simpa only [row_u_048, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_049).2.1

private theorem row_l_049 : (witnessRow 49).l = 91360124189182871150486624773541567 := by decide
private theorem row_u_049 : (witnessRow 49).u = 97068530320256516364872076015165206 := by decide
theorem row_log_049 : RowLogBounds 49 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_049, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_049).1
  · simpa only [row_u_049, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_050).2.1

private theorem row_l_050 : (witnessRow 50).l = 97068530320256516364872019579734001 := by decide
private theorem row_u_050 : (witnessRow 50).u = 103009900924098777218533166038198601 := by decide
theorem row_log_050 : RowLogBounds 50 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_050, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_050).1
  · simpa only [row_u_050, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_051).2.1

private theorem row_l_051 : (witnessRow 51).l = 103009900924098777218533107322775975 := by decide
private theorem row_u_051 : (witnessRow 51).u = 109188895290165026024255462902865455 := by decide
theorem row_log_051 : RowLogBounds 51 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_051, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_051).1
  · simpa only [row_u_051, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_052).2.1

private theorem row_l_052 : (witnessRow 52).l = 109188895290165026024255401862303063 := by decide
private theorem row_u_052 : (witnessRow 52).u = 115610172707910635094824480468801339 := by decide
theorem row_log_052 : RowLogBounds 52 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_052, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_052).1
  · simpa only [row_u_052, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_053).2.1

private theorem row_l_053 : (witnessRow 53).l = 115610172707910635094824417057950838 := by decide
private theorem row_u_053 : (witnessRow 53).u = 122278392466790976743025732595641826 := by decide
theorem row_log_053 : RowLogBounds 53 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_053, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_053).1
  · simpa only [row_u_053, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_054).2.1

private theorem row_l_054 : (witnessRow 54).l = 122278392466790976743025666769354869 := by decide
private theorem row_u_054 : (witnessRow 54).u = 129198213856261423281644733143022489 := by decide
theorem row_log_054 : RowLogBounds 54 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_054, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_054).1
  · simpa only [row_u_054, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_055).2.1

private theorem row_l_055 : (witnessRow 55).l = 129198213856261423281644664856150731 := by decide
private theorem row_u_055 : (witnessRow 55).u = 136374296165777347023466995970578904 := by decide
theorem row_log_055 : RowLogBounds 55 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_055, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_055).1
  · simpa only [row_u_055, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_056).2.1

theorem block_006_all_rows (i : ℕ)
    (hlo : 48 ≤ i) (hhi : i < 56) : RowLogBounds i := by
  interval_cases i <;> first
    | exact row_log_048
    | exact row_log_049
    | exact row_log_050
    | exact row_log_051
    | exact row_log_052
    | exact row_log_053
    | exact row_log_054
    | exact row_log_055

#print axioms block_006_all_rows
end GPT6RealPanelLog
