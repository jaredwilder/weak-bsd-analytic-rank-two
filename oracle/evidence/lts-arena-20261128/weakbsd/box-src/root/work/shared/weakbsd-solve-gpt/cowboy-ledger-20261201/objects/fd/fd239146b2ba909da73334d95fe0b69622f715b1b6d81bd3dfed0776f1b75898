import FormalConjectures.Millennium.BSD
import Mathlib
/-! Honest analytic continuation ingredient: cusp-form coefficient matching on Re(s)>2. -/
namespace GPT62ModularBridge
open Complex UpperHalfPlane ModularFormClass
open scoped Real ModularForm
variable {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
variable {F : Type*} [FunLike F UpperHalfPlane ℂ] [CuspFormClass F Γ 2]

theorem matching_coefficients_give_Lseries (f : F) (a : ℕ → ℂ)
    (hz : a 0 = 0)
    (ha : ∀ n, a n =
       (UpperHalfPlane.qExpansion Γ.strictWidthInfty ⇑f).coeff n)
    (s : ℂ) (hs : 2 < s.re) :
    LSeries a s =
      (Γ.strictWidthInfty : ℂ)^(-s) *
        ModularForm.L (by norm_num : (0 : ℤ) < 2) f s := by
  rw [LSeries_def₀ hz]
  have h := CuspForm.hasSum_L
    (hk := show (0 : ℤ) < 2 by norm_num) f
    (show (2 : ℝ) / 2 + 1 < s.re by norm_num; exact hs)
  have he := h.tsum_eq
  simpa only [ha] using he

#print axioms matching_coefficients_give_Lseries
end GPT62ModularBridge
