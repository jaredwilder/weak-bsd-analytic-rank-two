import GZKPairJet
import FearlessSquarefreeMoments
import Mathlib
/-!
SOLVE campaign: reduce the genuinely proven rank-3 E2605 weak BSD
problem to ONE explicit third heat moment at the CANONICAL 2*pi scale,
conditional solely on the stated classical Gross-Zagier-Kolyvagin
analytic-rank-one => algebraic-rank-one input (not yet formalized in Lean).

We use an actual germ-uniqueness result to transport the first
three central Mellin jets from the self-dual odd FEPair at its
canonical scale to the *explicit* heat kernel at c=2*pi.
No imaginary parity hypothesis and no axiom is silently introduced.
-/
namespace GPT6Close
open FearlessSquarefreeAnalytic FearlessSemiprimeRank3
open FearlessSemiprimePair FearlessSquarefreeMoments
open Complex MeasureTheory Set

theorem E2605_weakBSD_iff_canonical_M3_nonzero_of_GZK
    (hGK : LowAnalyticOrderRigidity2605) :
    WeierstrassCurve.Affine.NumberField.WeakBSD (W 2605).toAffine ↔
      FearlessSquarefreeMoments.moment 2605 3 ≠ 0 := by
  obtain ⟨c,P,hc,hfg,h0,hg,hk,he,hf,hm⟩ :=
    FearlessSemiprimeRank3.E2605_pair
  let G := Gnorm (Complex.log (c:ℂ))
  have hdP : Differentiable ℂ P.Λ :=
    fun s => P.differentiableAt_Λ (Or.inr h0) (Or.inr hg)
  have hdG : Differentiable ℂ G := Gnorm_differentiable _
  have hG1 : G 1 ≠ 0 := Gnorm_one_ne_zero _
  have hLPair : HasseWeil.HasAnalyticContinuation
      (W 2605).toAffine (G * P.Λ) := by
    refine ⟨fun s => (hdG.mul hdP).analyticAt s, ?_⟩
    intro s hs
    simpa [G,Pi.mul_apply,mul_comm] using hm s hs
  have h0jet : iteratedDeriv 0 P.Λ 1 = 0 := by
    apply FearlessClaudeJet.forced_parity_jet P hfg h0 hg hk 0
    rw [he]; norm_num
  have h1jet : iteratedDeriv 1 P.Λ 1 = 0 :=
    E2605_first_jet_zero_for_any_signed_pair hGK
      c P hc hfg h0 hg hk he hm
  have h2jet : iteratedDeriv 2 P.Λ 1 = 0 := by
    apply FearlessClaudeJet.forced_parity_jet P hfg h0 hg hk 2
    rw [he]; norm_num
  have hPge3 : (3:ℕ∞) ≤ analyticOrderAt P.Λ 1 := by
    apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero
      (hdP.analyticAt 1)).mpr
    intro j hj
    interval_cases j
    · exact h0jet
    · exact h1jet
    · exact h2jet
  let f : ℝ → ℂ :=
    FearlessUniversalMellin.heat (W 2605) (2*Real.pi)
  let G0 : ℂ → ℂ :=
    Gnorm (Complex.log ((2*Real.pi:ℝ):ℂ))
  have hRapid : FearlessJet.Rapid f :=
    FearlessSquarefreeMoments.heat_rapid 2605
      (by norm_num) (by norm_num)
      FearlessClose2605Final.squarefree_2605 (by norm_num)
  have hdM : Differentiable ℂ (mellin f) :=
    FearlessJet.mellin_entire f hRapid
  have hdG0 : Differentiable ℂ G0 := Gnorm_differentiable _
  have hG01 : G0 1 ≠ 0 := Gnorm_one_ne_zero _
  have hL0 : HasseWeil.HasAnalyticContinuation
      (W 2605).toAffine ((mellin f)*G0) := by
    refine ⟨fun s => (hdM.mul hdG0).analyticAt s, ?_⟩
    intro s hs
    exact FearlessUniversalMellin.heat_match
      (W 2605) (2*Real.pi) (by positivity) s hs
  have hGerm : (G*P.Λ) =ᶠ[nhds (1:ℂ)] ((mellin f)*G0) :=
    (ContinuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      ((hdG.mul hdP) 1).continuousAt
      ((hdM.mul hdG0) 1).continuousAt).mp
      (hLPair.hasMeromorphicContinuation.unique
        hL0.hasMeromorphicContinuation 1)
  have hOrders : analyticOrderAt (G*P.Λ) 1 =
      analyticOrderAt ((mellin f)*G0) 1 :=
    analyticOrderAt_congr hGerm
  have hOrdM : analyticOrderAt P.Λ 1 =
      analyticOrderAt (mellin f) 1 := by
    rw [analyticOrderAt_mul (hdG.analyticAt 1) (hdP.analyticAt 1),
      analyticOrderAt_mul (hdM.analyticAt 1) (hdG0.analyticAt 1),
      (hdG.analyticAt 1).analyticOrderAt_eq_zero.mpr hG1,
      (hdG0.analyticAt 1).analyticOrderAt_eq_zero.mpr hG01,
      zero_add,add_zero] at hOrders
    exact hOrders
  have hMbelow3 : ∀ j < 3, iteratedDeriv j (mellin f) 1 = 0 := by
    apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero
      (hdM.analyticAt 1)).mp
    rwa [←hOrdM]
  have hMomBelow3 :
      ∀ j < 3, FearlessSquarefreeMoments.moment 2605 j = 0 := by
    intro j hj
    have hJet := FearlessJet.central_jet f hRapid j
    change iteratedDeriv j (mellin f) 1 =
      FearlessSquarefreeMoments.moment 2605 j at hJet
    exact hJet.symm.trans (hMbelow3 j hj)
  have hIff := FearlessSquarefreeMoments.weakBSD_iff_moments
    2605 (by norm_num) (by norm_num)
    FearlessClose2605Final.squarefree_2605 (by norm_num)
  rw [FearlessClose2605Final.rank_exact] at hIff
  constructor
  · intro hBSD
    exact (hIff.mp hBSD).2
  · intro hM3
    exact hIff.mpr ⟨hMomBelow3,hM3⟩

#print axioms E2605_weakBSD_iff_canonical_M3_nonzero_of_GZK
end GPT6Close
