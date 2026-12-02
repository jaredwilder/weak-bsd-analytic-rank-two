import GZKRank3Bridge
import FearlessSquarefreeMoments
import Mathlib
/-!
Universal pair form of Gross-Zagier-Kolyvagin's low-rank obstruction,
specialized to the genuinely verified E2605 rank-three curve.
GZK remains an EXPLICIT unproved Mathlib premise; all derivations
below are checked fully without sorry and without new axioms.
-/
namespace GPT6Close
open FearlessSquarefreeAnalytic FearlessSemiprimeRank3
open FearlessSemiprimePair Complex MeasureTheory Set

theorem E2605_first_jet_zero_for_any_signed_pair
    (hGK : LowAnalyticOrderRigidity2605)
    (c : ℝ) (P : WeakFEPair ℂ) (hc : 0<c)
    (hfg : P.g=P.f) (h0 : P.f₀=0) (hg : P.g₀=0)
    (hk : P.k=2) (he : P.ε=(-1:ℂ))
    (hm : ∀ s:ℂ, 3/2<s.re →
      P.Λ s * Gnorm (Complex.log (c:ℂ)) s =
        (W 2605).toAffine.LSeries s) :
    iteratedDeriv 1 P.Λ 1 = 0 := by
  let G := Gnorm (Complex.log (c:ℂ))
  have hd : Differentiable ℂ P.Λ :=
    fun s => P.differentiableAt_Λ (Or.inr h0) (Or.inr hg)
  have hG : Differentiable ℂ G := Gnorm_differentiable _
  have hG1 : G 1 ≠ 0 := Gnorm_one_ne_zero _
  have hL : HasseWeil.HasAnalyticContinuation
      (W 2605).toAffine (G * P.Λ) := by
    refine ⟨fun s => (hG.mul hd).analyticAt s, ?_⟩
    intro s hs
    simpa [G,Pi.mul_apply,mul_comm] using hm s hs
  have hzero : iteratedDeriv 0 P.Λ 1 = 0 := by
    apply FearlessClaudeJet.forced_parity_jet P hfg h0 hg hk 0
    rw [he]; norm_num
  by_contra hn
  have hPorder : analyticOrderAt P.Λ 1 = (1:ℕ) := by
    apply (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero
      (hd.analyticAt 1)).mpr
    refine ⟨?_,hn⟩
    intro j hjlt
    have : j = 0 := by omega
    subst j
    exact hzero
  have hLorder : analyticOrderAt (G*P.Λ) 1 = (1:ℕ) := by
    rw [analyticOrderAt_mul (hG.analyticAt 1) (hd.analyticAt 1),
      (hG.analyticAt 1).analyticOrderAt_eq_zero.mpr hG1, hPorder]
    norm_num
  have hbound := hGK (G*P.Λ) hL hLorder
  rw [FearlessClose2605Final.rank_exact] at hbound
  omega

#print axioms E2605_first_jet_zero_for_any_signed_pair
end GPT6Close
