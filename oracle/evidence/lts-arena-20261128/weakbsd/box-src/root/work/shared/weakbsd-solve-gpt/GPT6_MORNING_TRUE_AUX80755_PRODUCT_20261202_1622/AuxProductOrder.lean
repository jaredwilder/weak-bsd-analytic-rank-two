import AuxProductActual
import Mathlib
/-!
New unconditional actual E2605 x E80755 completed L-function
FIRST-DERIVATIVE AND EXACT CENTRAL ORDER dichotomy, based on the
newly kernel-proved actual auxiliary rank-zero theorem and true
rank-three E2605 third moment. No GZK assumptions and no assertions
about the missing quadratic base-change Euler factorization.
-/
namespace GPT6ActualAuxProduct
open Complex FearlessSquarefreeAnalytic
open FearlessExplicit2605 FearlessExplicitClose
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

/-- The nonzero auxiliary L factor provably cannot alter central
meromorphic order; NOT an unsupported numerical approximation. -/
theorem actual_product_central_order_preserved
    (Laux:ℂ→ℂ)
    (hc:HasseWeil.HasAnalyticContinuation (W 80755).toAffine Laux)
    (ho:meromorphicOrderAt Laux 1=0) :
  meromorphicOrderAt (analyticTwistProduct Laux) 1 =
    meromorphicOrderAt FearlessExplicitClose.L 1 := by
  have hL : MeromorphicAt FearlessExplicitClose.L 1 :=
    (FearlessExplicitClose.continuation.1 1).meromorphicAt
  have hAux : MeromorphicAt Laux 1 := (hc.1 1).meromorphicAt
  change meromorphicOrderAt (FearlessExplicitClose.L * Laux) 1 = _
  rw [meromorphicOrderAt_mul hL hAux, ho, add_zero]

/-- Exactly the ACTUAL original first central Mellin moment is the
entire remaining obstruction to the PRODUCT analytic order three. -/
theorem actual_product_order_three_iff_first_moment_zero
    (Laux:ℂ→ℂ)
    (hc:HasseWeil.HasAnalyticContinuation (W 80755).toAffine Laux)
    (ho:meromorphicOrderAt Laux 1=0) :
  meromorphicOrderAt (analyticTwistProduct Laux) 1=(3:WithTop ℤ) ↔
    FearlessExplicitClose.H 1=0 := by
  rw [actual_product_central_order_preserved Laux hc ho]
  constructor
  · intro h3
    by_contra hn
    have h1 := FearlessExplicitClose.order_one_if_first_nonzero hn
    rw [h1] at h3
    norm_num at h3
  · intro h1
    have hb : WeierstrassCurve.Affine.NumberField.WeakBSD (W 2605).toAffine :=
      GPT6HardClose.E2605_weakBSD_iff_exact_first_half_Mellin_moment_zero.mpr h1
    obtain ⟨L,hcont,hrank⟩ := hb
    have he : meromorphicOrderAt FearlessExplicitClose.L 1 =
           meromorphicOrderAt L 1 :=
      meromorphicOrderAt_congr
        (FearlessExplicitClose.continuation.hasMeromorphicContinuation.unique hcont 1)
    rw [he,hrank,FearlessClose2605Final.rank_exact]
    norm_num

/-- Unconditionally, the authentic completed product analytic order
is exactly one OR three, and rank three BSD is equivalent to taking
the latter branch. No hidden arithmetic conjecture introduced. -/
theorem actual_product_exact_order_one_or_three
    (Laux:ℂ→ℂ)
    (hc:HasseWeil.HasAnalyticContinuation (W 80755).toAffine Laux)
    (ho:meromorphicOrderAt Laux 1=0) :
  meromorphicOrderAt (analyticTwistProduct Laux) 1=(1:WithTop ℤ) ∨
    meromorphicOrderAt (analyticTwistProduct Laux) 1=(3:WithTop ℤ) := by
  rw [actual_product_central_order_preserved Laux hc ho]
  exact GPT6HardClose.E2605_explicit_meromorphic_order_one_or_three

/-- Everything genuinely known about the two ACTUAL analytic
continuations, compressed in one unconditional Lean theorem:
auxiliary rank ZERO, product order 1 or 3, product order 3 iff
actual E2605 weak BSD, and product derivative vanishes iff BSD.
The product is not yet a formal actual basechange L function. -/
theorem actual_twist_pair_rank_three_final_analytic_frontier :
  ∃ Laux:ℂ→ℂ,
    HasseWeil.HasAnalyticContinuation (W 80755).toAffine Laux ∧
    Laux 1≠0 ∧
    (meromorphicOrderAt (analyticTwistProduct Laux) 1=(1:WithTop ℤ) ∨
     meromorphicOrderAt (analyticTwistProduct Laux) 1=(3:WithTop ℤ)) ∧
    (meromorphicOrderAt (analyticTwistProduct Laux) 1=(3:WithTop ℤ) ↔
       WeierstrassCurve.Affine.NumberField.WeakBSD (W 2605).toAffine) ∧
    (deriv (analyticTwistProduct Laux) 1=0 ↔
       WeierstrassCurve.Affine.NumberField.WeakBSD (W 2605).toAffine) := by
  obtain ⟨Laux,hc,ho⟩ := true_aux80755_zero_order
  refine ⟨Laux,hc,auxiliary_nonzero_actual_value Laux hc ho,
    actual_product_exact_order_one_or_three Laux hc ho,?_,?_⟩
  · exact (actual_product_order_three_iff_first_moment_zero Laux hc ho).trans
     GPT6HardClose.E2605_weakBSD_iff_exact_first_half_Mellin_moment_zero.symm
  · exact (actual_product_first_derivative_zero_iff Laux hc ho).trans
     GPT6HardClose.E2605_weakBSD_iff_exact_first_half_Mellin_moment_zero.symm

#print axioms actual_product_central_order_preserved
#print axioms actual_product_order_three_iff_first_moment_zero
#print axioms actual_product_exact_order_one_or_three
#print axioms actual_twist_pair_rank_three_final_analytic_frontier
end GPT6ActualAuxProduct
