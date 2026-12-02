import E2605NormalizedRapid
import GZKRank3Bridge
import FearlessSquarefreeMoments
import Mathlib
/-!
SOLVE: actual E2605 weak BSD is EXACTLY the proposition that the
analytic Mellin order of its EXPLICIT SELFDUAL heat is three. This
is a genuine equivalent target for the specific rank-three curve,
without GZK or positivity assumptions. No admitted upstream BSD used.
-/
namespace GPT6Close
open Complex FearlessSquarefreeAnalytic FearlessSemiprimeRank3
open FearlessSemiprimePair MeasureTheory Set

theorem E2605_signed_pair_mellin_eq_normalized :
    E2605_signed_pair.Λ =
    mellin (FearlessUniversalMellin.heat (W 2605) selfdualScale) := by
  funext s
  rw [WeakFEPair.Λ_eq_mellin_of_zero' E2605_signed_pair rfl rfl]
  unfold mellin
  refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
  rw [E2605_signed_pair_f_eq_heat t ht]

theorem E2605_normalized_L_analytic :
    HasseWeil.HasAnalyticContinuation (W 2605).toAffine
      (Gnorm (Complex.log (selfdualScale:ℂ)) *
        mellin (FearlessUniversalMellin.heat (W 2605) selfdualScale)) := by
  let F := FearlessUniversalMellin.heat (W 2605) selfdualScale
  let G := Gnorm (Complex.log (selfdualScale:ℂ))
  have hdF : Differentiable ℂ (mellin F) :=
    FearlessJet.mellin_entire F E2605_normalized_heat_rapid
  have hdG : Differentiable ℂ G := Gnorm_differentiable _
  refine ⟨fun s => (hdG.mul hdF).analyticAt s,?_⟩
  intro s hs
  simpa only [Pi.mul_apply,mul_comm] using
    FearlessUniversalMellin.heat_match (W 2605)
      selfdualScale selfdualScale_pos s hs

theorem E2605_weakBSD_iff_normalized_mellin_order_three :
    WeierstrassCurve.Affine.NumberField.WeakBSD (W 2605).toAffine ↔
      analyticOrderAt
        (mellin (FearlessUniversalMellin.heat (W 2605) selfdualScale)) 1 = 3 := by
  let F := FearlessUniversalMellin.heat (W 2605) selfdualScale
  let G := Gnorm (Complex.log (selfdualScale:ℂ))
  let L := G * mellin F
  have hL : HasseWeil.HasAnalyticContinuation (W 2605).toAffine L :=
    E2605_normalized_L_analytic
  have hdF : Differentiable ℂ (mellin F) :=
    FearlessJet.mellin_entire F E2605_normalized_heat_rapid
  have hdG : Differentiable ℂ G := Gnorm_differentiable _
  have hG1 : G 1 ≠ 0 := Gnorm_one_ne_zero _
  have hOrder : meromorphicOrderAt L 1 =
      (analyticOrderAt (mellin F) 1).map (Nat.cast : ℕ → ℤ) := by
    rw [(hL.1 1).meromorphicOrderAt_eq]
    change (analyticOrderAt (G * mellin F) 1).map (Nat.cast : ℕ → ℤ) = _
    rw [analyticOrderAt_mul (hdG.analyticAt 1) (hdF.analyticAt 1),
      (hdG.analyticAt 1).analyticOrderAt_eq_zero.mpr hG1, zero_add]
  constructor
  · intro hBSD
    obtain ⟨L',hL',hr⟩ := hBSD
    have hc : meromorphicOrderAt L 1 =
        Module.finrank ℤ (W 2605).toAffine.Point := by
      rwa [meromorphicOrderAt_congr
        (hL.hasMeromorphicContinuation.unique hL' 1)]
    rw [hOrder, FearlessClose2605Final.rank_exact] at hc
    change (analyticOrderAt (mellin F) 1).map (Nat.cast : ℕ → ℤ) =
       ((3:ℤ):WithTop ℤ) at hc
    have hcan : ENat.map (Nat.cast : ℕ → ℤ) ((3:ℕ):ℕ∞) =
        ((3:ℤ):WithTop ℤ) := ENat.map_natCast _ _
    rw [← hcan, ENat.map_natCast_inj] at hc
    exact hc
  · intro hOrd
    refine ⟨L,hL.hasMeromorphicContinuation,?_⟩
    rw [hOrder,hOrd,FearlessClose2605Final.rank_exact]
    rfl

#print axioms E2605_signed_pair_mellin_eq_normalized
#print axioms E2605_normalized_L_analytic
#print axioms E2605_weakBSD_iff_normalized_mellin_order_three
end GPT6Close
