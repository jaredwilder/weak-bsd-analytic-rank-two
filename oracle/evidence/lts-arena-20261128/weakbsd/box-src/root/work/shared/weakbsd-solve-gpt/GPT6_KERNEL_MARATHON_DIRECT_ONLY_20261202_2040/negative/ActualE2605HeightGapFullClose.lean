import E2605HeightGap
import CMTraceMap
import ActualPeerK31E2605HeightTransport
import ActualUnconditionalBothFrobSigns
import K5000OrderDichotomy
/-! DIRECT, original E2605 weak BSD from ACTUAL quantitative NT height gap.
No free variable for normalization m, no GZ identity inserted as axiom.
Prove exact full target; reveal real missing math via trace_state. -/
namespace ExactFullCloseViaHeightGap
open WeierstrassCurve WeierstrassCurve.Affine FearlessSquarefreeAnalytic
set_option maxHeartbeats 15000000
set_option maxRecDepth 20000

theorem actual_E2605_weakBSD_from_genuine_heegner_height :
  WeierstrassCurve.Affine.NumberField.WeakBSD (W 2605).toAffine := by
  have h3 := GPT6HardClose.E2605_explicit_third_half_moment_positive
  have hrank := FearlessClose2605Final.rank_exact
  have hRealHeight := FullBSDGZHeight.true_actual_K31_E2605_peer_NT_positive_iff_nontorsion
  have hHeegnerTrace := FearlessGeometry.cmSum
  -- Try to instantiate the actual original rank-3 root via the quantitative
  -- height criterion; no custom/implicit analytic height equality may enter.
  apply FearlessHeight.E2605_BSD_of_height_gap
  · trace_state
    first | exact? | aesop
  · trace_state
    first | exact? | aesop
  · trace_state
    first | exact? | aesop
  · trace_state
    first | exact? | aesop

#print axioms actual_E2605_weakBSD_from_genuine_heegner_height
end ExactFullCloseViaHeightGap
