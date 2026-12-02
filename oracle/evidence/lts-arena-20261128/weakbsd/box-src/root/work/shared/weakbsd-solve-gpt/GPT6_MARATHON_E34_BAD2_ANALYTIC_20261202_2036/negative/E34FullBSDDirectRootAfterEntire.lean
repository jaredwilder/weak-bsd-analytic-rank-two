import E34OriginalClaudeCurveAnalyticClosure
import FormalConjectures.Millennium.BSD
import Mathlib
/-! DIRECT FULL E34 WEAK BSD ROOT REFIRE after actual unconditional
R2.E algebraic rank2 AND actual analytic Hasse-Weil continuation.
No sidequest, no abstract surrogate. This file must STAY NEGATIVE unless
actual central meromorphic order=2 is kernel-proved. -/
namespace E34BSDRoot
open E34AllNative WeierstrassCurve

set_option maxHeartbeats 1500000

theorem actual_original_E34_weakBSD :
  WeierstrassCurve.Affine.NumberField.WeakBSD R2.E := by
  obtain ⟨L,hL⟩ := original_R2_E34_has_clean_analytic_continuation
  have hRank : Module.finrank ℤ R2.E.Point = 2 :=
    E34DirectAnalytic.actual_E34_algebraic_rank_two_no_axiom
  refine ⟨L,hL.hasMeromorphicContinuation,?_⟩
  rw [hRank]
  trace_state
  exact?

#print axioms actual_original_E34_weakBSD
end E34BSDRoot
