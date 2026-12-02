import InverseSummability
import Mathlib
/-!
SOLVE campaign: a simple verified analytic inverse from absolute
convergence of a Dirichlet convolution pair. Useful as a reusable
common theorem independent of elliptic curve internals.
-/
namespace GPT6Campaign3
open Complex

theorem normalized_LSeries_inverse_of_summable
    (A I : ArithmeticFunction ℂ)
    (hI : A * I = 1) (s : ℂ)
    (hA : LSeriesSummable (fun n => A n) s)
    (hInv : LSeriesSummable (fun n => I n) s) :
    LSeries (fun n => I n) s = (LSeries (fun n => A n) s)⁻¹ := by
  have hc := congrArg
    (fun B : ArithmeticFunction ℂ => LSeries (fun n => B n) s) hI
  rw [ArithmeticFunction.LSeries_mul' hA hInv] at hc
  have hRight : LSeries (fun n => (1:ArithmeticFunction ℂ) n) s = 1 := by
    change LSeries (fun n => (1:ArithmeticFunction ℂ) n) s = 1
    rw [ArithmeticFunction.one_eq_delta,LSeries_delta]
    rfl
  rw [hRight] at hc
  have hn : LSeries (fun n => A n) s ≠ 0 := by
    intro hz
    rw [hz,zero_mul] at hc
    exact zero_ne_one hc
  apply mul_left_cancel₀ hn
  rw [hc, mul_inv_cancel₀ hn]

#print axioms normalized_LSeries_inverse_of_summable
end GPT6Campaign3
