import PanelLogBase
import RealNodePair_038
import RealNodePair_039
/-! Original 617-cell real log certificate: block 038, rows 304-311.
Each row value and both true endpoint inequalities are checked by Lean.
Python only generated the proof obligations; it is not trusted. -/
namespace GPT6RealPanelLog
open GPT6WitnessBridge FearlessGridWitness
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
private theorem row_l_304 : (witnessRow 304).l = 21816706644922841358226458563440952115 := by decide
private theorem row_u_304 : (witnessRow 304).u = 22032712080622144341015028705374649587 := by decide
theorem row_log_304 : RowLogBounds 304 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_304, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_304).1
  · simpa only [row_u_304, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_305).2.1

private theorem row_l_305 : (witnessRow 305).l = 22032712080622144341015011905675160714 := by decide
private theorem row_u_305 : (witnessRow 305).u = 22250138599605335879203163884781116182 := by decide
theorem row_log_305 : RowLogBounds 305 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_305, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_305).1
  · simpa only [row_u_305, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_306).2.1

private theorem row_l_306 : (witnessRow 306).l = 22250138599605335879203146974737295438 := by decide
private theorem row_u_306 : (witnessRow 306).u = 22468990861161871345103666305237847263 := by decide
theorem row_log_306 : RowLogBounds 306 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_306, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_306).1
  · simpa only [row_u_306, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_307).2.1

private theorem row_l_307 : (witnessRow 307).l = 22468990861161871345103649284479898855 := by decide
private theorem row_u_307 : (witnessRow 307).u = 22689273524581206111029321480604599429 := by decide
theorem row_log_307 : RowLogBounds 307 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_307, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_307).1
  · simpa only [row_u_307, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_308).2.1

private theorem row_l_308 : (witnessRow 308).l = 22689273524581206111029304348725135732 := by decide
private theorem row_u_308 : (witnessRow 308).u = 22910991249152795549292914924741653509 := by decide
theorem row_log_308 : RowLogBounds 308 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_308, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_308).1
  · simpa only [row_u_308, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_309).2.1

private theorem row_l_309 : (witnessRow 309).l = 22910991249152795549292897681147320598 := by decide
private theorem row_u_309 : (witnessRow 309).u = 23134148694166095032207232151511867566 := by decide
theorem row_log_309 : RowLogBounds 309 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_309, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_309).1
  · simpa only [row_u_309, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_310).2.1

private theorem row_l_310 : (witnessRow 310).l = 23134148694166095032207214794744299170 := by decide
private theorem row_u_310 : (witnessRow 310).u = 23358750518910559932085058674790044966 := by decide
theorem row_log_310 : RowLogBounds 310 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_310, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_310).1
  · simpa only [row_u_310, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_311).2.1

private theorem row_l_311 : (witnessRow 311).l = 23358750518910559932085041199592792066 := by decide
private theorem row_u_311 : (witnessRow 311).u = 23584801382675645621239180008503304174 := by decide
theorem row_log_311 : RowLogBounds 311 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_311, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_311).1
  · simpa only [row_u_311, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_312).2.1

theorem block_038_all_rows (i : ℕ)
    (hlo : 304 ≤ i) (hhi : i < 312) : RowLogBounds i := by
  interval_cases i <;> first
    | exact row_log_304
    | exact row_log_305
    | exact row_log_306
    | exact row_log_307
    | exact row_log_308
    | exact row_log_309
    | exact row_log_310
    | exact row_log_311

#print axioms block_038_all_rows
end GPT6RealPanelLog
