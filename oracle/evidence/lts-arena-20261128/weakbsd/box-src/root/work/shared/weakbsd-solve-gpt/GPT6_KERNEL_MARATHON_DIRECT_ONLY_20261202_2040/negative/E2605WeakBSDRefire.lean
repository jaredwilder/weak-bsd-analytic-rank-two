import ActualE2605H1FiniteTail500k
import K5000FirstMomentOnly
set_option maxRecDepth 20000

theorem true_original_E2605_weakBSD_full :
  WeierstrassCurve.Affine.NumberField.WeakBSD (FearlessSquarefreeAnalytic.W 2605).toAffine := by
  apply GPT6HardClose.E2605_weakBSD_iff_exact_first_half_Mellin_moment_zero.mpr
  have hTiny := ExactE2605H1Tail.true_E2605_H1_first_500000_certified_error_lt_1e68
  trace_state
  assumption
#print axioms true_original_E2605_weakBSD_full
