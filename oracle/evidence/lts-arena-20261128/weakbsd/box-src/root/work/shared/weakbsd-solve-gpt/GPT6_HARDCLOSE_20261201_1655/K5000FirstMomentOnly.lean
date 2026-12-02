import K5000OrderDichotomy
import Mathlib
/-!
SOLVE strongest unconditional equivalence for one actual rank-three
E2605: after proving H(3)>0 via fully kernel-audited true CM 5000
Fourier certificate, E2605 WEAK BSD holds IF AND ONLY IF exactly one
specific still-open scalar identity H(1)=0, the FIRST central signed
Mellin moment at the genuine self-dual scale.

No arbitrary number-theoretic black box or numerical coefficient gate
remains; a published GZK rank-one theorem would imply H1=0 but is
absent from Lean, and analytic E2605 rank could still be 1.
-/
namespace GPT6HardClose
open FearlessExplicit2605 FearlessSquarefreeAnalytic Complex
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem E2605_weakBSD_iff_exact_first_half_Mellin_moment_zero :
    WeierstrassCurve.Affine.NumberField.WeakBSD (W 2605).toAffine ↔
      FearlessExplicitClose.H 1 = 0 := by
  constructor
  · rintro ⟨K,hK,hRank⟩
    have hCanon := FearlessExplicitClose.continuation
    have hOrdEq := meromorphicOrderAt_congr
      (hCanon.hasMeromorphicContinuation.unique hK 1)
    rw [hRank,FearlessClose2605Final.rank_exact] at hOrdEq
    have hOrdP : analyticOrderAt P.Λ 1 = (3:ℕ) :=
      (FearlessExplicitClose.order_iff 3).mp hOrdEq
    have hd : Differentiable ℂ P.Λ :=
      fun s => P.differentiableAt_Λ (Or.inr rfl) (Or.inr rfl)
    obtain ⟨hVan,_⟩ :=
      (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero
        (hd.analyticAt 1)).mp hOrdP
    have hJet1 : iteratedDeriv 1 P.Λ 1 = 0 :=
      hVan 1 (by decide)
    rw [FearlessExplicitClose.jet_half 1 (by decide)] at hJet1
    have hReal : (2 * FearlessExplicitClose.H 1:ℝ) = 0 := by
      exact_mod_cast hJet1
    linarith
  · intro h1
    exact FearlessExplicitClose.rank3_of_first_third
      h1 (ne_of_gt E2605_explicit_third_half_moment_positive)

#print axioms E2605_weakBSD_iff_exact_first_half_Mellin_moment_zero
end GPT6HardClose
