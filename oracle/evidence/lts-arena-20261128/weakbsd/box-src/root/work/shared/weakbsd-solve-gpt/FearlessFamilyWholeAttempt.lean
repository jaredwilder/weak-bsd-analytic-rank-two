import FearlessSquarefreeMoments
/-! Exact unrestricted target. Failure is intentional evidence, not a proof. -/
open Filter Set MeasureTheory Complex
theorem fearless_family_whole : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  let f := FearlessUniversalMellin.heat E (2*Real.pi)
  let G := Gnorm (Complex.log ((2*Real.pi:ℝ):ℂ))
  have hf : FearlessJet.Rapid f := by
    exact?
  have hd := FearlessJet.mellin_entire f hf
  have hm : HasseWeil.HasAnalyticContinuation E (G * mellin f) := by
    refine ⟨fun s => ((Gnorm_differentiable _).mul hd).analyticAt s,?_⟩
    intro s hs
    simpa [f,G,Pi.mul_apply,mul_comm] using
      FearlessUniversalMellin.heat_match E (2*Real.pi) (by positivity) s hs
  have hr : analyticOrderAt (mellin f) 1 = Module.finrank ℤ E.Point := by
    exact?
  refine ⟨G*mellin f,hm.hasMeromorphicContinuation,?_⟩
  rw [meromorphicOrderAt_mul_of_ne_zero ((Gnorm_differentiable _).analyticAt 1)
    (Gnorm_one_ne_zero _), (hd.analyticAt 1).meromorphicOrderAt_eq,hr]
  rfl
#print axioms fearless_family_whole
