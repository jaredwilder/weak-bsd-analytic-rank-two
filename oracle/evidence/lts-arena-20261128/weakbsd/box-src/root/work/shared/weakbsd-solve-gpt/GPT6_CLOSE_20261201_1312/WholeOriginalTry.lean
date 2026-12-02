
import FearlessExplicitClose
import Mathlib
/-! Full unchanged BSD target: the universal heat-jet route without
unproved prerequisites or admitted L-function continuation. Genuine attack
must fail at the universal rapid-decay and derivative-vs-rank obligations. -/
namespace GPT6FullAttempt20261201
open Complex MeasureTheory Set
theorem whole_unrestricted :
    type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  let f : ℝ → ℂ :=
    FearlessUniversalMellin.heat E (2*Real.pi)
  let G : ℂ → ℂ :=
    Gnorm (Complex.log (((2*Real.pi):ℝ):ℂ))
  have hrapid : FearlessJet.Rapid f := by
    first | assumption | aesop
  have hd := FearlessJet.mellin_entire f hrapid
  have hL : HasseWeil.HasAnalyticContinuation E (G * mellin f) := by
    refine ⟨fun s => ((Gnorm_differentiable _).mul hd).analyticAt s, ?_⟩
    intro s hs
    simpa [f,G,Pi.mul_apply,mul_comm] using
      FearlessUniversalMellin.heat_match E (2*Real.pi) (by positivity) s hs
  have hrank : analyticOrderAt (mellin f) 1 =
      Module.finrank ℤ E.Point := by
    apply FearlessJet.exact_order f hrapid
    · first | assumption | aesop
    · first | assumption | aesop
  refine ⟨G*mellin f, hL.hasMeromorphicContinuation, ?_⟩
  rw [meromorphicOrderAt_mul_of_ne_zero
       ((Gnorm_differentiable _).analyticAt 1)
       (Gnorm_one_ne_zero _),
      (hd.analyticAt 1).meromorphicOrderAt_eq,
      hrank]
  rfl

#print axioms whole_unrestricted
end GPT6FullAttempt20261201
