import EllipticInverseLog
import Mathlib
/-!
SOLVE campaign: completely unconditional convergent inverse Euler
Dirichlet series equals the actual reciprocal of the rational elliptic
L-series throughout the explicit half-plane Re(s)>5.
No analytic continuation, modularity, or BSD input.
-/
namespace GPT6Campaign3
set_option maxHeartbeats 800000
open Complex

theorem elliptic_inverse_series_value_right
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (s : ℂ) (hs : (5:ℝ) < s.re) :
    ∃ (I : ArithmeticFunction ℂ),
      (E.LFunction : ArithmeticFunction ℂ) * I = 1 ∧
      LSeries (fun n => I n) s = (E.LSeries s)⁻¹ := by
  obtain ⟨I,hI,habs⟩ := elliptic_dirichlet_inverse_summable_above_five E
  let A : ArithmeticFunction ℂ := E.LFunction
  have hAbsA : LSeriesSummable (fun n => A n) s :=
    HasseWeilR1H1.LSeriesSummable_of_gt_three_halves E (by linarith)
  have hc := congrArg
    (fun B : ArithmeticFunction ℂ => LSeries (fun n => B n) s) hI
  rw [ArithmeticFunction.LSeries_mul' hAbsA (habs s hs)] at hc
  have hRight : LSeries (fun n => (1:ArithmeticFunction ℂ) n) s = 1 := by
    change LSeries (fun n => (1:ArithmeticFunction ℂ) n) s = 1
    rw [ArithmeticFunction.one_eq_delta,LSeries_delta]
    rfl
  rw [hRight] at hc
  have hNonzero : E.LSeries s ≠ 0 := elliptic_LSeries_nonzero_four E s (by linarith)
  refine ⟨I,hI,?_⟩
  apply mul_left_cancel₀ hNonzero
  change (E.LSeries s) * LSeries (fun n => I n) s =
    (E.LSeries s) * (E.LSeries s)⁻¹
  rw [mul_inv_cancel₀ hNonzero]
  exact hc

#print axioms elliptic_inverse_series_value_right
end GPT6Campaign3
