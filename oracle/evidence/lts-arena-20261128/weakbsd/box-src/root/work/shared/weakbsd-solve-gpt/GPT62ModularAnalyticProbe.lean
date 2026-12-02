import FormalConjectures.Millennium.BSD
import Mathlib
/-! Global holomorphy of the uncompleted cusp form L-series with width factor. -/
namespace GPT62ModularAnalyticProbe
open Complex UpperHalfPlane ModularFormClass
open scoped Real ModularForm
variable {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
variable {F : Type*} [FunLike F UpperHalfPlane ℂ] [CuspFormClass F Γ 2]

theorem uncompleted_modular_L_entire (f : F) :
    Differentiable ℂ (fun s : ℂ =>
      (Γ.strictWidthInfty : ℂ)^(-s) *
        ModularForm.L (by norm_num : (0 : ℤ) < 2) f s) := by
  have hw : (Γ.strictWidthInfty : ℂ) ≠ 0 := by
    exact_mod_cast Γ.strictWidthInfty_pos.ne'
  have hc : Differentiable ℂ
      (fun s : ℂ => (Γ.strictWidthInfty : ℂ)^(-s)) := by
    exact (differentiable_id.neg).const_cpow (Or.inl hw)
  exact hc.mul (CuspForm.differentiable_L
    (by norm_num : (0 : ℤ) < 2) f)
#print axioms uncompleted_modular_L_entire
end GPT62ModularAnalyticProbe
