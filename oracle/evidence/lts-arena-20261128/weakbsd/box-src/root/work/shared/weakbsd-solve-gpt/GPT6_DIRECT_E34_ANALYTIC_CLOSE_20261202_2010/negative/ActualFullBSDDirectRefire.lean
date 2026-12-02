import E34ProofPrefix
import E34ActualTwistAnalyticAttack
import ClaudeE34ManinComplex
import FearlessSquarefreeAnalytic
import FormalConjectures.Millennium.BSD
/-! REFIRE: The actual unrestricted and E34 BSD targets, not a surrogate.
No admitted input may count as kernel closure. This file is intentionally
NOT in positive releases; the #print axioms exposes circular Mathlib admissions. -/
namespace FullBSDDirectRefire

/-- The actual unrestricted Millennium weak BSD target. -/
theorem universal_full_weakBSD :
    ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
      WeierstrassCurve.Affine.NumberField.WeakBSD E := by
  intro E hE
  -- Closest available library declaration is itself explicitly admitted.
  exact WeierstrassCurve.Affine.NumberField.weakBSD E

#print axioms universal_full_weakBSD

/-- The actual E34 weak BSD target (no analytic or finite generation premises).
The second goal is the completed analytic central rank equality. -/
theorem E34_full_weakBSD_without_extra_premises :
    WeierstrassCurve.Affine.NumberField.WeakBSD R2.E := by
  have hMW : Module.Finite ℤ R2.E.Point :=
    EllipticCurveRank.mordell_weil R2.E
  letI : Module.Finite ℤ R2.E.Point := hMW
  have hRank : Module.finrank ℤ R2.E.Point=2 := E34_rank_eq_two
  have hManin :=
    E34ManinCertificate.true_E34_actual_complex_quadratic_character_Farey_period_cancellation
  -- The true 136-character Manin homology cancellation does not YET
  -- define the cusp-integral M_f32, nor identify L(E34,1) with it.
  obtain ⟨L,hAnalytic⟩ :=
    HasseWeil.exists_hasAnalyticContinuation_rat R2.E.toProjective
  refine ⟨L,hAnalytic.hasMeromorphicContinuation,?_⟩
  rw [hRank]
  -- Genuine exact order=2 is absent despite numerical PARI output.
  trace_state
  exact?

#print axioms E34_full_weakBSD_without_extra_premises
end FullBSDDirectRefire
