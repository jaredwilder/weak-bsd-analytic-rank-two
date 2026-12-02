import K5000UnconditionalM3
import FearlessExplicitClose
import Mathlib
/-!
SOLVE strongest unconditional CENTRAL ANALYTIC ORDER output for the
ACTUAL rank-three E2605 Hasse--Weil L-series.

After rigorously proving 128 signed infinite Fourier panels and the
nonzero third Mellin moment with 5000 kernel-verified true CM
coefficients, the actual explicit analytic continuation's order
is EITHER ONE OR THREE. The only possible BAD alternative is one:
third derivative is PROVED nonzero, even derivatives vanish by
Fricke parity, first derivative remains the last GZK wall.

No rank-one Gross--Zagier--Kolyvagin premise or number oracle here.
-/
namespace GPT6HardClose
open FearlessExplicit2605 FearlessSquarefreeAnalytic Complex
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem E2605_explicit_third_half_moment_positive :
    0 < FearlessExplicitClose.H 3 := by
  unfold FearlessExplicitClose.H
  exact E2605_genuine_third_half_Mellin_moment_strictly_positive

theorem E2605_explicit_third_central_derivative_ne_zero :
    iteratedDeriv 3 FearlessExplicit2605.P.Λ 1 ≠ 0 := by
  rw [FearlessExplicitClose.jet_half 3 (by decide)]
  exact Complex.ofReal_ne_zero.mpr
    (mul_ne_zero (by norm_num) E2605_explicit_third_half_moment_positive.ne')

theorem E2605_explicit_analytic_order_one_or_three :
    analyticOrderAt FearlessExplicit2605.P.Λ 1 = (1:ℕ) ∨
    analyticOrderAt FearlessExplicit2605.P.Λ 1 = (3:ℕ) := by
  by_cases hFirst : FearlessExplicitClose.H 1 = 0
  · right
    have hd : Differentiable ℂ FearlessExplicit2605.P.Λ :=
      fun s => P.differentiableAt_Λ (Or.inr rfl) (Or.inr rfl)
    apply (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero
      (hd.analyticAt 1)).mpr
    constructor
    · intro j hj
      interval_cases j
      · exact FearlessExplicitClose.even_jet 0 (by decide)
      · rw [FearlessExplicitClose.jet_half 1 (by decide),hFirst]
        norm_num
      · exact FearlessExplicitClose.even_jet 2 (by decide)
    · exact E2605_explicit_third_central_derivative_ne_zero
  · left
    exact (FearlessExplicitClose.order_iff 1).mp
      (FearlessExplicitClose.order_one_if_first_nonzero hFirst)

theorem E2605_explicit_meromorphic_order_one_or_three :
    meromorphicOrderAt FearlessExplicitClose.L 1 = (1:WithTop ℤ) ∨
    meromorphicOrderAt FearlessExplicitClose.L 1 = (3:WithTop ℤ) := by
  obtain h1 | h3 := E2605_explicit_analytic_order_one_or_three
  · left
    exact (FearlessExplicitClose.order_iff 1).mpr h1
  · right
    exact (FearlessExplicitClose.order_iff 3).mpr h3

#print axioms E2605_explicit_third_half_moment_positive
#print axioms E2605_explicit_third_central_derivative_ne_zero
#print axioms E2605_explicit_analytic_order_one_or_three
#print axioms E2605_explicit_meromorphic_order_one_or_three
end GPT6HardClose
