import FearlessSemiprimeRank3
import Mathlib
/-!
GPL-6 closing campaign, 2026-12-01.
A **CONDITIONAL**, fully kernel checked Gross-Zagier-Kolyvagin
rank-one obstruction for E_2605. The published GZK implication
is not formalized in Mathlib and is NOT assumed as an axiom;
it is an explicit hypothesis of each resulting theorem.
Source of input rank three, true entire continuation, and
root number -1: FearlessSemiprimeRank3 and FearlessClose2605Final.
-/
namespace GPT6Close
open FearlessSquarefreeAnalytic FearlessSemiprimeRank3
open FearlessSemiprimePair Complex MeasureTheory Set

/-- The classical analytic-rank-one => algebraic-rank-one theorem,
    specialized to actual E2605 and separately stated as a premise.
    NOT a proven Lean theorem and not an axiom. -/
def LowAnalyticOrderRigidity2605 : Prop :=
  ∀ (L : ℂ → ℂ),
    HasseWeil.HasAnalyticContinuation (W 2605).toAffine L →
    analyticOrderAt L 1 = (1:ℕ) →
    Module.finrank ℤ (W 2605).toAffine.Point ≤ 1

/-- Under the separately identified (classical GZK) low-rank
rigidity premise, the actual E2605 heat kernel has vanishing
first Mellin moment at the scale of its already kernel-certified
odd functional equation. -/
theorem first_moment_zero_of_rank_one_rigidity
    (hGK : LowAnalyticOrderRigidity2605) :
    ∃ c : ℝ, 0 < c ∧
      (∀ j : ℕ, Even j → moment c j = 0) ∧
      moment c 1 = 0 := by
  obtain ⟨c,P,hc,hfg,h0,hg,hk,he,hf,hm⟩ :=
    FearlessSemiprimeRank3.E2605_pair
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
  have hj (j : ℕ) : iteratedDeriv j P.Λ 1 = moment c j := by
    rw [FearlessClaudeJet.pair_central_jet P h0 hg j]
    unfold moment
    exact setIntegral_congr_fun measurableSet_Ioi
      (fun t ht => by rw [hf t ht])
  have hv (j : ℕ) (h_even : Even j) : moment c j = 0 := by
    rw [← hj]
    apply FearlessClaudeJet.forced_parity_jet P hfg h0 hg hk j
    rw [he, h_even.neg_one_pow]
    norm_num
  refine ⟨c,hc,hv,?_⟩
  by_contra h1
  have h0jet : iteratedDeriv 0 P.Λ 1 = 0 := by
    rw [hj]
    exact hv 0 (by decide)
  have h1jet : iteratedDeriv 1 P.Λ 1 ≠ 0 := by
    rwa [hj]
  have hPorder : analyticOrderAt P.Λ 1 = (1:ℕ) := by
    apply (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero
      (hd.analyticAt 1)).mpr
    refine ⟨?_,h1jet⟩
    intro j hjlt
    have : j = 0 := by omega
    subst j
    exact h0jet
  have hLorder : analyticOrderAt (G*P.Λ) 1 = (1:ℕ) := by
    rw [analyticOrderAt_mul (hG.analyticAt 1) (hd.analyticAt 1),
      (hG.analyticAt 1).analyticOrderAt_eq_zero.mpr hG1, hPorder]
    norm_num
  have hbound := hGK (G*P.Λ) hL hLorder
  rw [FearlessClose2605Final.rank_exact] at hbound
  omega

#print axioms first_moment_zero_of_rank_one_rigidity
end GPT6Close
