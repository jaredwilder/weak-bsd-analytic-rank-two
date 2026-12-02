import FearlessSemiprimeRank3
import Mathlib
/-!
The 2605 rank-three problem reduces to a *single* nonzero third central Mellin
moment, provided the established (but NOT FORMALIZED HERE) implication from
Gross--Zagier--Kolyvagin, analytic rank 1 => algebraic rank 1, is supplied.
The implication is an explicit hypothesis, not a local axiom or a proof.
-/
namespace GPT6CloseRankThree
open FearlessSemiprimeRank3 FearlessSquarefreeAnalytic FearlessSemiprimePair
open FearlessClose2605Final Complex MeasureTheory Set

/-- The classical Gross--Zagier--Kolyvagin rank-one theorem, stated as
an explicit *unproved formal prerequisite* for the particular 2605 curve.
Do not confuse this Prop with a Lean theorem proving it. -/
def PublishedGZK2605 : Prop :=
  ∀ (L : ℂ → ℂ),
    HasseWeil.HasAnalyticContinuation (W 2605).toAffine L →
    meromorphicOrderAt L 1 = (1 : WithTop ℤ) →
    Module.finrank ℤ (W 2605).toAffine.Point = 1

/-- For the genuine signed self-dual functional-equation model of E2605,
the central first moment must vanish if GZK is available. -/
theorem first_moment_zero_of_gzk (hGZK : PublishedGZK2605) :
    ∃ c : ℝ, 0 < c ∧ moment c 1 = 0 := by
  obtain ⟨c, P, hc, hfg, h0, hg, hk, he, hf, hm⟩ :=
    FearlessSemiprimeRank3.E2605_pair
  let G : ℂ → ℂ := Gnorm (Complex.log (c : ℂ))
  have hd : Differentiable ℂ P.Λ :=
    fun s => P.differentiableAt_Λ (Or.inr h0) (Or.inr hg)
  have hG : Differentiable ℂ G := Gnorm_differentiable _
  have hG1 : G 1 ≠ 0 := Gnorm_one_ne_zero _
  have hL : HasseWeil.HasAnalyticContinuation (W 2605).toAffine (G * P.Λ) := by
    refine ⟨fun s => (hG.mul hd).analyticAt s, ?_⟩
    intro s hs
    simpa [G, Pi.mul_apply, mul_comm] using hm s hs
  have hjet (j : ℕ) : iteratedDeriv j P.Λ 1 = moment c j := by
    rw [FearlessClaudeJet.pair_central_jet P h0 hg j]
    unfold moment
    exact setIntegral_congr_fun measurableSet_Ioi (fun t ht => by rw [hf t ht])
  have hjet0 : iteratedDeriv 0 P.Λ 1 = 0 := by
    apply FearlessClaudeJet.forced_parity_jet P hfg h0 hg hk 0
    rw [he]
    norm_num
  refine ⟨c, hc, ?_⟩
  by_contra hneq
  have hjet1 : iteratedDeriv 1 P.Λ 1 ≠ 0 := by
    rw [hjet 1]
    exact hneq
  have hOrdP : analyticOrderAt P.Λ 1 = 1 := by
    apply (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (hd.analyticAt 1)).mpr
    constructor
    · intro j hj
      have hj0 : j = 0 := by omega
      subst j
      exact hjet0
    · exact hjet1
  have hOrdL : meromorphicOrderAt (G * P.Λ) 1 = (1 : WithTop ℤ) := by
    rw [meromorphicOrderAt_mul_of_ne_zero (hG.analyticAt 1) hG1,
      (hd.analyticAt 1).meromorphicOrderAt_eq, hOrdP]
    rfl
  have hRankOne := hGZK (G * P.Λ) hL hOrdL
  rw [FearlessClose2605Final.rank_exact] at hRankOne
  norm_num at hRankOne

#print axioms first_moment_zero_of_gzk
end GPT6CloseRankThree
