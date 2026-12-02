import GPT62PrimeToContinuationNoHM
import Mathlib
/-! Construct a multiplicative arithmetic function directly from normalized
weight-2 cuspform q-coefficients and prove exact elliptic continuation
from prime-power matching alone. (No modularity theorem assumed or asserted.) -/
namespace GPT6CampaignEigenform
open Complex UpperHalfPlane ModularFormClass
open scoped Real ModularForm
variable {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
variable {F : Type*} [FunLike F UpperHalfPlane ℂ] [CuspFormClass F Γ 2]

noncomputable def coefficients (f : F) : ArithmeticFunction ℂ :=
  ⟨(fun n => (UpperHalfPlane.qExpansion Γ.strictWidthInfty ⇑f).coeff n),
    CuspFormClass.qExpansion_coeff_zero f Γ.strictWidthInfty_pos
      Γ.strictWidthInfty_mem_strictPeriods⟩

theorem coefficients_multiplicative (f : F)
    (h1 : (UpperHalfPlane.qExpansion Γ.strictWidthInfty ⇑f).coeff 1 = 1)
    (hcop : ∀ m n : ℕ, m.Coprime n →
      (UpperHalfPlane.qExpansion Γ.strictWidthInfty ⇑f).coeff (m*n) =
      (UpperHalfPlane.qExpansion Γ.strictWidthInfty ⇑f).coeff m *
        (UpperHalfPlane.qExpansion Γ.strictWidthInfty ⇑f).coeff n) :
    (coefficients f).IsMultiplicative := by
  constructor
  · exact h1
  · intro m n hmn
    exact hcop m n hmn

theorem continuation_from_eigenform_prime_powers
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (f : F)
    (h1 : (UpperHalfPlane.qExpansion Γ.strictWidthInfty ⇑f).coeff 1 = 1)
    (hcop : ∀ m n : ℕ, m.Coprime n →
      (UpperHalfPlane.qExpansion Γ.strictWidthInfty ⇑f).coeff (m*n) =
      (UpperHalfPlane.qExpansion Γ.strictWidthInfty ⇑f).coeff m *
        (UpperHalfPlane.qExpansion Γ.strictWidthInfty ⇑f).coeff n)
    (hpow : ∀ p k : ℕ, p.Prime →
      ((E.LFunction (p^k) : ℤ) : ℂ) =
        (UpperHalfPlane.qExpansion Γ.strictWidthInfty ⇑f).coeff (p^k)) :
    ∃ L : ℂ → ℂ, HasseWeil.HasAnalyticContinuation E L := by
  let g := coefficients f
  apply GPT62PrimeToContinuationNoHM.continuation_of_modular_prime_power_match E f g
  · exact coefficients_multiplicative f h1 hcop
  · intro n
    rfl
  · intro p k hp
    exact hpow p k hp

#print axioms coefficients_multiplicative
#print axioms continuation_from_eigenform_prime_powers
end GPT6CampaignEigenform
