import PanelLogBase
import RealNodePair_034
import RealNodePair_035
/-! Original 617-cell real log certificate: block 034, rows 272-279.
Each row value and both true endpoint inequalities are checked by Lean.
Python only generated the proof obligations; it is not trusted. -/
namespace GPT6RealPanelLog
open GPT6WitnessBridge FearlessGridWitness
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
private theorem row_l_272 : (witnessRow 272).l = 15626983488337355240263390103817249483 := by decide
private theorem row_u_272 : (witnessRow 272).u = 15799974363784661031416091294664654886 := by decide
theorem row_log_272 : RowLogBounds 272 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_272, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_272).1
  · simpa only [row_u_272, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_273).2.1

private theorem row_l_273 : (witnessRow 273).l = 15799974363784661031416079517596625242 := by decide
private theorem row_u_273 : (witnessRow 273).u = 15974237225253283463959226078291840866 := by decide
theorem row_log_273 : RowLogBounds 273 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_273, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_273).1
  · simpa only [row_u_273, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_274).2.1

private theorem row_l_274 : (witnessRow 274).l = 15974237225253283463959214214559204345 := by decide
private theorem row_u_274 : (witnessRow 274).u = 16149776732032677910205591659463882761 := by decide
theorem row_log_274 : RowLogBounds 274 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_274, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_274).1
  · simpa only [row_u_274, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_275).2.1

private theorem row_l_275 : (witnessRow 275).l = 16149776732032677910205579707883149107 := by decide
private theorem row_u_275 : (witnessRow 275).u = 16326597543412299742467973552052420034 := by decide
theorem row_log_275 : RowLogBounds 275 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_275, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_275).1
  · simpa only [row_u_275, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_276).2.1

private theorem row_l_276 : (witnessRow 276).l = 16326597543412299742467961508434578572 := by decide
private theorem row_u_276 : (witnessRow 276).u = 16504704318681604333059157269970534089 := by decide
theorem row_log_276 : RowLogBounds 276 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_276, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_276).1
  · simpa only [row_u_276, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_277).2.1

private theorem row_l_277 : (witnessRow 277).l = 16504704318681604333059145117616366396 := by decide
private theorem row_u_277 : (witnessRow 277).u = 16684101717130047054291928327303566220 := by decide
theorem row_log_277 : RowLogBounds 277 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_277, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_277).1
  · simpa only [row_u_277, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_278).2.1

private theorem row_l_278 : (witnessRow 278).l = 16684101717130047054291916000025588223 := by decide
private theorem row_u_278 : (witnessRow 278).u = 16864794398047083278479072238818027551 := by decide
theorem row_log_278 : RowLogBounds 278 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_278, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_278).1
  · simpa only [row_u_278, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_279).2.1

private theorem row_l_279 : (witnessRow 279).l = 16864794398047083278479059483831306038 := by decide
private theorem row_u_279 : (witnessRow 279).u = 17046787020722168377933374521849998939 := by decide
theorem row_log_279 : RowLogBounds 279 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_279, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_279).1
  · simpa only [row_u_279, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_280).2.1

theorem block_034_all_rows (i : ℕ)
    (hlo : 272 ≤ i) (hhi : i < 280) : RowLogBounds i := by
  interval_cases i <;> first
    | exact row_log_272
    | exact row_log_273
    | exact row_log_274
    | exact row_log_275
    | exact row_log_276
    | exact row_log_277
    | exact row_log_278
    | exact row_log_279

#print axioms block_034_all_rows
end GPT6RealPanelLog
