import E2605NormalizedOrder
import GZKRank3Bridge
import FearlessClaudeJet
import FearlessSquarefreeMoments
import Mathlib
/-!
SOLVE campaign: strongest honest kernel theorem at this point.
For actual E2605, whose Mordell-Weil rank=3 is independently
kernel-proved, the published Gross-Zagier-Kolyvagin implication,
explicitly isolated as a NON-PROVEN hypothesis, yields:
      WeakBSD(E2605) ↔ M3(selfdualScale) ≠ 0.
Unlike earlier conditional results, M3 is the literal logarithmic
third moment at EXACT c0=2*pi/sqrt(32*2605^2), precisely the scale of
the independent rational interval certificate. No mismatched scale.
-/
namespace GPT6Close
open Complex FearlessSquarefreeAnalytic FearlessSemiprimeRank3
open FearlessSemiprimePair MeasureTheory Set
set_option maxHeartbeats 1000000

private noncomputable abbrev F := FearlessUniversalMellin.heat (W 2605) selfdualScale

private theorem E2605_zero_even_deriv (j : ℕ) (hj : Even j) :
    iteratedDeriv j (mellin F) 1 = 0 := by
  let P := E2605_signed_pair
  have h : iteratedDeriv j P.Λ 1 = 0 := by
    apply FearlessClaudeJet.forced_parity_jet
      P (by rfl) (by rfl) (by rfl) (by rfl) j
    rw [show P.ε = (-1:ℂ) by
      change ((-1:ℝ):ℂ) = -1
      norm_num, hj.neg_one_pow]
    norm_num
  rw [E2605_signed_pair_mellin_eq_normalized] at h
  exact h

private theorem E2605_first_derivative_zero_of_GZK
    (hGK : LowAnalyticOrderRigidity2605) :
    iteratedDeriv 1 (mellin F) 1 = 0 := by
  have hdF : Differentiable ℂ (mellin F) :=
    FearlessJet.mellin_entire F E2605_normalized_heat_rapid
  have hz0 : iteratedDeriv 0 (mellin F) 1 = 0 :=
    E2605_zero_even_deriv 0 (by decide)
  by_contra hn
  have hOrdF : analyticOrderAt (mellin F) 1 = (1:ℕ) := by
    apply (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero
      (hdF.analyticAt 1)).mpr
    refine ⟨?_,hn⟩
    intro k hk
    have h : k=0 := by omega
    subst k
    exact hz0
  let G := Gnorm (Complex.log (selfdualScale:ℂ))
  have hdG : Differentiable ℂ G := Gnorm_differentiable _
  have hG1 : G 1 ≠ 0 := Gnorm_one_ne_zero _
  have hOrdL : analyticOrderAt (G*mellin F) 1 = (1:ℕ) := by
    rw [analyticOrderAt_mul (hdG.analyticAt 1) (hdF.analyticAt 1),
      (hdG.analyticAt 1).analyticOrderAt_eq_zero.mpr hG1,hOrdF]
    norm_num
  have hbound := hGK (G*mellin F) E2605_normalized_L_analytic hOrdL
  rw [FearlessClose2605Final.rank_exact] at hbound
  omega

theorem E2605_normalized_moments_below_three_zero
    (hGK : LowAnalyticOrderRigidity2605) :
    ∀ j < 3,
      (∫ t in Ioi (0:ℝ),
        Real.log t ^ j • F t) = 0 := by
  intro j hj
  have h0 := E2605_zero_even_deriv 0 (by decide)
  have h1 := E2605_first_derivative_zero_of_GZK hGK
  have h2 := E2605_zero_even_deriv 2 (by decide)
  have hj0 : iteratedDeriv j (mellin F) 1 = 0 := by
    interval_cases j
    · exact h0
    · exact h1
    · exact h2
  exact (FearlessJet.central_jet F
    E2605_normalized_heat_rapid j).symm.trans hj0

theorem E2605_weakBSD_iff_normalized_M3_nonzero_of_GZK
    (hGK : LowAnalyticOrderRigidity2605) :
    WeierstrassCurve.Affine.NumberField.WeakBSD (W 2605).toAffine ↔
      (∫ t in Ioi (0:ℝ),
        Real.log t ^ 3 •
          FearlessUniversalMellin.heat (W 2605) selfdualScale t) ≠ 0 := by
  have hBelow := E2605_normalized_moments_below_three_zero hGK
  have hRapid := E2605_normalized_heat_rapid
  have hdF : Differentiable ℂ (mellin F) :=
    FearlessJet.mellin_entire F hRapid
  have hOrderIff :
      analyticOrderAt (mellin F) 1 = (3:ℕ) ↔
      (∫ t in Ioi (0:ℝ), Real.log t ^ 3 • F t) ≠ 0 := by
    constructor
    · intro hOrder hZero
      have h := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero
          (hdF.analyticAt 1)).mp hOrder
      exact h.2 ((FearlessJet.central_jet F hRapid 3).trans hZero)
    · intro hNonzero
      exact FearlessJet.exact_order F hRapid 3 hBelow hNonzero
  exact E2605_weakBSD_iff_normalized_mellin_order_three.trans hOrderIff

#print axioms E2605_normalized_moments_below_three_zero
#print axioms E2605_weakBSD_iff_normalized_M3_nonzero_of_GZK
end GPT6Close
