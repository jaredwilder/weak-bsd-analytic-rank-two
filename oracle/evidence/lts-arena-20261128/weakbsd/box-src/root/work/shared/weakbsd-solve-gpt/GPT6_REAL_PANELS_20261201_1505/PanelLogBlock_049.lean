import PanelLogBase
import RealNodePair_049
import RealNodePair_050
/-! Original 617-cell real log certificate: block 049, rows 392-399.
Each row value and both true endpoint inequalities are checked by Lean.
Python only generated the proof obligations; it is not trusted. -/
namespace GPT6RealPanelLog
open GPT6WitnessBridge FearlessGridWitness
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
private theorem row_l_392 : (witnessRow 392).l = 46776383584861630029049141528077891182 := by decide
private theorem row_u_392 : (witnessRow 392).u = 47135280109578291100343872185224058675 := by decide
theorem row_log_392 : RowLogBounds 392 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_392, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_392).1
  · simpa only [row_u_392, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_393).2.1

private theorem row_l_393 : (witnessRow 393).l = 47135280109578291100343833833082039771 := by decide
private theorem row_u_393 : (witnessRow 393).u = 47496007735050913490563271631995378292 := by decide
theorem row_log_393 : RowLogBounds 393 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_393, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_393).1
  · simpa only [row_u_393, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_394).2.1

private theorem row_l_394 : (witnessRow 394).l = 47496007735050913490563233084428748228 := by decide
private theorem row_u_394 : (witnessRow 394).u = 47858571120568952572020163539465525507 := by decide
theorem row_log_394 : RowLogBounds 394 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_394, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_394).1
  · simpa only [row_u_394, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_395).2.1

private theorem row_l_395 : (witnessRow 395).l = 47858571120568952572020124795977652302 := by decide
private theorem row_u_395 : (witnessRow 395).u = 48222974925421863717027333421494135521 := by decide
theorem row_log_395 : RowLogBounds 395 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_395, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_395).1
  · simpa only [row_u_395, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_396).2.1

private theorem row_l_396 : (witnessRow 396).l = 48222974925421863717027294481588387760 := by decide
private theorem row_u_396 : (witnessRow 396).u = 48589223808899102297897566791940844099 := by decide
theorem row_log_396 : RowLogBounds 396 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_396, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_396).1
  · simpa only [row_u_396, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_397).2.1

private theorem row_l_397 : (witnessRow 397).l = 48589223808899102297897527655120589794 := by decide
private theorem row_u_397 : (witnessRow 397).u = 48957322430290123686943649164665287003 := by decide
theorem row_log_397 : RowLogBounds 397 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_397, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_397).1
  · simpa only [row_u_397, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_398).2.1

private theorem row_l_398 : (witnessRow 398).l = 48957322430290123686943609830433894171 := by decide
private theorem row_u_398 : (witnessRow 398).u = 49327275448884383256478366053527099413 := by decide
theorem row_log_398 : RowLogBounds 398 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_398, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_398).1
  · simpa only [row_u_398, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_399).2.1

private theorem row_l_399 : (witnessRow 399).l = 49327275448884383256478326521387936455 := by decide
private theorem row_u_399 : (witnessRow 399).u = 49699087523971336378814502972385917113 := by decide
theorem row_log_399 : RowLogBounds 399 := by
  unfold RowLogBounds
  constructor
  · simpa only [row_l_399, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_399).1
  · simpa only [row_u_399, Int.cast_ofNat, Int.cast_zero] using (real_node_pair_400).2.1

theorem block_049_all_rows (i : ℕ)
    (hlo : 392 ≤ i) (hhi : i < 400) : RowLogBounds i := by
  interval_cases i <;> first
    | exact row_log_392
    | exact row_log_393
    | exact row_log_394
    | exact row_log_395
    | exact row_log_396
    | exact row_log_397
    | exact row_log_398
    | exact row_log_399

#print axioms block_049_all_rows
end GPT6RealPanelLog
