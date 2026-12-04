import GlobalProduct
import GapDConv1
import Mathlib.NumberTheory.LSeries.Convolution
namespace BSDExcept
local instance : Fact (∀ r:ℚ,r^2 ≠ (-31:ℚ)+0*r) := ⟨fun r h=>by nlinarith [sq_nonneg r]⟩
open ArithmeticFunction
theorem E_elliptic : E.IsElliptic := by
  constructor
  apply isUnit_iff_ne_zero.mpr
  change (FearlessSquarefreeCoeff.EnQ (2605:ℤ)).Δ ≠ 0
  rw [FearlessSquarefreeCoeff.EnQ_Δ]
  norm_num
theorem Et_elliptic : Et.IsElliptic := by
  constructor
  apply isUnit_iff_ne_zero.mpr
  change (FearlessSquarefreeCoeff.EnQ (80755:ℤ)).Δ ≠ 0
  rw [FearlessSquarefreeCoeff.EnQ_Δ]
  norm_num
theorem coeff_convolution :
    (fun n : ℕ => (EK.LFunction n : ℂ)) =
      LSeries.convolution (fun n : ℕ => (E.LFunction n : ℂ)) (fun n : ℕ => (Et.LFunction n : ℂ)) := by
  funext n
  rw [native_global_LFunction, ArithmeticFunction.mul_apply]
  simp [LSeries.convolution, map_sum, map_mul]
  apply Finset.sum_congr rfl
  intro x hx
  have h := Nat.mem_divisorsAntidiagonal.mp hx
  have h1 : x.1 ≠ 0 := by intro hz; rw [hz, zero_mul] at h; exact h.2 h.1.symm
  have h2 : x.2 ≠ 0 := by intro hz; rw [hz, mul_zero] at h; exact h.2 h.1.symm
  simp [toArithmeticFunction, h1, h2]
theorem native_global_LSeries (s : ℂ) (hs : 3 / 2 < s.re) :
    EK.LSeries s = E.LSeries s * Et.LSeries s := by
  letI := E_elliptic
  letI := Et_elliptic
  have hE : LSeriesSummable (fun n : ℕ => (E.LFunction n : ℂ)) s := LFc_summable E s hs
  have hEt : LSeriesSummable (fun n : ℕ => (Et.LFunction n : ℂ)) s := LFc_summable Et s hs
  change LSeries (fun n : ℕ => (EK.LFunction n : ℂ)) s = _
  rw [coeff_convolution]
  exact LSeries_convolution' hE hEt
theorem native_global_continuation {L Lt : ℂ → ℂ}
    (hL : HasseWeil.HasAnalyticContinuation E L)
    (ht : HasseWeil.HasAnalyticContinuation Et Lt) :
    HasseWeil.HasAnalyticContinuation EK (fun s => L s * Lt s) := by
  refine ⟨fun z => (hL.1 z).mul (ht.1 z), ?_⟩
  intro s hs
  change L s * Lt s = EK.LSeries s
  rw [native_global_LSeries s hs, hL.2 s hs, ht.2 s hs]
#print axioms coeff_convolution
#print axioms native_global_LSeries
#print axioms native_global_continuation
end BSDExcept
