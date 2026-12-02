import FinalAuxClose
import K5000FirstMomentOnly
import Mathlib
/-!
Direct actual central L-series product strike using the newly kernel
certified analytic rank zero of E80755 and actual E2605 Mellin derivative.
This proves a precise analytic product analogue of the imaginary
quadratic base-change L-series, without claiming the missing algebraic
Heegner height/Gross-Zagier theorem, Euler factorization of basechange,
or rational Euler-system Selmer control.
-/
namespace GPT6ActualAuxProduct
open Complex FearlessSquarefreeAnalytic
open FearlessExplicit2605 FearlessExplicitClose
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

/-- The newer independent exact binned million-term certificate gives a
true analytic continuation L80755 with order zero at the centre. -/
theorem true_aux80755_zero_order :
  ∃ Laux:ℂ→ℂ,
    HasseWeil.HasAnalyticContinuation (W 80755).toAffine Laux ∧
    meromorphicOrderAt Laux 1=0 :=
  CrossCloseLattice.actual_E80755_analytic_rank_zero

/-- A meromorphic-order-zero entire function has a NONZERO central
value, not just a formal abstract order count. -/
theorem auxiliary_nonzero_actual_value (Laux:ℂ→ℂ)
   (hc:HasseWeil.HasAnalyticContinuation (W 80755).toAffine Laux)
   (ho:meromorphicOrderAt Laux 1=0) : Laux 1≠0 := by
  have he := (hc.1 (1:ℂ)).meromorphicOrderAt_eq
  rw [ho] at he
  have hz : analyticOrderAt Laux 1=0 := by
    cases h:analyticOrderAt Laux (1:ℂ) with
    | top => simp [h] at he
    | coe n =>
      cases n with
      | zero => simpa using h
      | succ k =>
        rw [h] at he
        change (0:WithTop ℤ) = ENat.map Nat.cast (↑(k+1)) at he
        rw [ENat.map_natCast] at he
        have hk : ((k+1:ℕ):ℤ)=0 :=
          WithTop.coe_eq_zero.mp he.symm
        omega
  exact (hc.1 (1:ℂ)).analyticOrderAt_eq_zero.mp hz

/-- The true E2605 completed L has exact central zero, without any
unproved central derivative cancellation. Root number -1 forces it. -/
theorem true_E2605_L_center_zero : FearlessExplicitClose.L 1=0 := by
  have hP : FearlessExplicit2605.P.Λ 1=0 := by
    have hh := FearlessExplicitClose.even_jet 0 (by decide)
    simpa [iteratedDeriv_zero] using hh
  simp [FearlessExplicitClose.L,hP]

/-- Literal product of the two independently genuine analytic L
continuations. It is not yet asserted to equal any specific basechange
L function without a separately verified Hasse-Weil Euler factorization. -/
noncomputable def analyticTwistProduct (Laux:ℂ→ℂ) : ℂ→ℂ :=
  fun s => FearlessExplicitClose.L s * Laux s

/-- Actual completed original E2605 central derivative, in terms of
the genuine first odd Mellin moment. This is NOT a free parameter. -/
theorem true_E2605_first_derivative_formula :
  deriv FearlessExplicitClose.L 1 =
    Gnorm (Complex.log (FearlessExplicit2605.C:ℂ)) 1 *
     ((2*FearlessExplicitClose.H 1:ℝ):ℂ) := by
  have hP : FearlessExplicit2605.P.Λ 1=0 := by
    have hh := FearlessExplicitClose.even_jet 0 (by decide)
    simpa [iteratedDeriv_zero] using hh
  have hdP : deriv FearlessExplicit2605.P.Λ 1 =
        ((2*FearlessExplicitClose.H 1:ℝ):ℂ) := by
    have hh := FearlessExplicitClose.jet_half 1 (by decide)
    simpa [iteratedDeriv_one] using hh
  have hG : DifferentiableAt ℂ
      (Gnorm (Complex.log (FearlessExplicit2605.C:ℂ))) 1 :=
    (Gnorm_differentiable (Complex.log (FearlessExplicit2605.C:ℂ))).differentiableAt
  have hD : DifferentiableAt ℂ FearlessExplicit2605.P.Λ 1 :=
    FearlessExplicit2605.P.differentiableAt_Λ (Or.inr rfl) (Or.inr rfl)
  change deriv (Gnorm (Complex.log (FearlessExplicit2605.C:ℂ)) *
        FearlessExplicit2605.P.Λ) 1 = _
  rw [deriv_mul hG hD, hP, mul_zero, zero_add, hdP]

/-- The derivative of the actual product = actual original E2605
first Mellin moment times the nonzero auxiliary L value. -/
theorem actual_product_derivative_formula
   (Laux:ℂ→ℂ)
   (hc:HasseWeil.HasAnalyticContinuation (W 80755).toAffine Laux) :
   deriv (analyticTwistProduct Laux) 1 =
    Gnorm (Complex.log (FearlessExplicit2605.C:ℂ)) 1 *
     ((2*FearlessExplicitClose.H 1:ℝ):ℂ) * Laux 1 := by
  have h0 := true_E2605_L_center_zero
  have hD : DifferentiableAt ℂ FearlessExplicitClose.L 1 :=
    (FearlessExplicitClose.continuation.1 1).differentiableAt
  have hAux : DifferentiableAt ℂ Laux 1 := (hc.1 1).differentiableAt
  unfold analyticTwistProduct
  change deriv (FearlessExplicitClose.L * Laux) 1 = _
  rw [deriv_mul hD hAux, h0, zero_mul, add_zero,
      true_E2605_first_derivative_formula]

/-- Nonvanishing of the FULL PRODUCT first derivative is EQUIVALENT
to nonvanishing of the true E2605 first Mellin moment, since the
actual aux L80755 central L value is nonzero and the Gnorm factor is
nonzero. This is the exact analytic bridge ahead of GZK. -/
theorem actual_product_first_derivative_zero_iff (Laux:ℂ→ℂ)
    (hc:HasseWeil.HasAnalyticContinuation (W 80755).toAffine Laux)
    (ho:meromorphicOrderAt Laux 1=0) :
   deriv (analyticTwistProduct Laux) 1=0 ↔
    FearlessExplicitClose.H 1=0 := by
  rw [actual_product_derivative_formula Laux hc]
  have hG := Gnorm_one_ne_zero (Complex.log (FearlessExplicit2605.C:ℂ))
  have haux := auxiliary_nonzero_actual_value Laux hc ho
  simp only [mul_eq_zero, hG, haux, false_or]
  constructor
  · intro hn
    rcases hn with hn|hn
    · have hreal : (2*FearlessExplicitClose.H 1:ℝ)=0 :=
        Complex.ofReal_eq_zero.mp hn
      linarith
    · exact False.elim hn
  · intro h
    simp [h]

/-- UNCONDITIONAL: there is an actually derived, nonvanishing auxiliary
L80755 entire continuation, and its product with the actual E2605
continuation has first derivative zero IFF the original exact BSD first
moment is zero. This removes every unknown twist-nonvanishing gate. -/
theorem actual_E2605_E80755_twist_product_full_analytic_gate :
  ∃ Laux:ℂ→ℂ,
    HasseWeil.HasAnalyticContinuation (W 80755).toAffine Laux ∧
    Laux 1≠0 ∧
    (deriv (analyticTwistProduct Laux) 1=0 ↔
      FearlessExplicitClose.H 1=0) := by
  obtain ⟨Laux,hc,ho⟩ := true_aux80755_zero_order
  exact ⟨Laux,hc,auxiliary_nonzero_actual_value Laux hc ho,
    actual_product_first_derivative_zero_iff Laux hc ho⟩

#print axioms auxiliary_nonzero_actual_value
#print axioms true_E2605_L_center_zero
#print axioms true_E2605_first_derivative_formula
#print axioms actual_product_derivative_formula
#print axioms actual_product_first_derivative_zero_iff
#print axioms actual_E2605_E80755_twist_product_full_analytic_gate
end GPT6ActualAuxProduct
