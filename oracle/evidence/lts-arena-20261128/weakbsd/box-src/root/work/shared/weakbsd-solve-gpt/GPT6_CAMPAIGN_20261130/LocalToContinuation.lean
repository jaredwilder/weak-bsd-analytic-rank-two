import EigenformBridge
import PrimePowerRecurrence
import GPT62RationalEulerMult
import Mathlib
/-! Construct true analytic continuation from finitely stated local Euler and
Hecke recurrence data and the normalization / coprime Hecke relation.
The central-rank equality is still open. -/
namespace GPT6CampaignLocal
open Complex UpperHalfPlane ModularFormClass
open scoped Real ModularForm
variable {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
variable {F : Type*} [FunLike F UpperHalfPlane ℂ] [CuspFormClass F Γ 2]

theorem continuation_from_matching_local_recursions
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (f : F)
    (good : ℕ → Prop) (Q : ℕ → ℂ)
    (hf1 : (UpperHalfPlane.qExpansion Γ.strictWidthInfty ⇑f).coeff 1 = 1)
    (hcop : ∀ m n : ℕ, m.Coprime n →
      (UpperHalfPlane.qExpansion Γ.strictWidthInfty ⇑f).coeff (m*n) =
      (UpperHalfPlane.qExpansion Γ.strictWidthInfty ⇑f).coeff m *
        (UpperHalfPlane.qExpansion Γ.strictWidthInfty ⇑f).coeff n)
    (hp : ∀ p : ℕ, p.Prime →
      ((E.LFunction p : ℤ) : ℂ) =
        (UpperHalfPlane.qExpansion Γ.strictWidthInfty ⇑f).coeff p)
    (he_good : ∀ p k : ℕ, p.Prime → good p →
      ((E.LFunction (p^(k+2)) : ℤ) : ℂ) =
        (E.LFunction p : ℤ) *
          (E.LFunction (p^(k+1)) : ℤ) -
        Q p * (E.LFunction (p^k) : ℤ))
    (hf_good : ∀ p k : ℕ, p.Prime → good p →
      (UpperHalfPlane.qExpansion Γ.strictWidthInfty ⇑f).coeff (p^(k+2)) =
        (UpperHalfPlane.qExpansion Γ.strictWidthInfty ⇑f).coeff p *
          (UpperHalfPlane.qExpansion Γ.strictWidthInfty ⇑f).coeff (p^(k+1)) -
        Q p * (UpperHalfPlane.qExpansion Γ.strictWidthInfty ⇑f).coeff (p^k))
    (he_bad : ∀ p k : ℕ, p.Prime → ¬ good p →
      ((E.LFunction (p^(k+1)) : ℤ) : ℂ) =
        (E.LFunction p : ℤ) * (E.LFunction (p^k) : ℤ))
    (hf_bad : ∀ p k : ℕ, p.Prime → ¬ good p →
      (UpperHalfPlane.qExpansion Γ.strictWidthInfty ⇑f).coeff (p^(k+1)) =
        (UpperHalfPlane.qExpansion Γ.strictWidthInfty ⇑f).coeff p *
        (UpperHalfPlane.qExpansion Γ.strictWidthInfty ⇑f).coeff (p^k)) :
    ∃ L : ℂ → ℂ, HasseWeil.HasAnalyticContinuation E L := by
  let a : ℕ → ℂ := fun n => ((E.LFunction n : ℤ) : ℂ)
  let b : ℕ → ℂ :=
    fun n => (UpperHalfPlane.qExpansion Γ.strictWidthInfty ⇑f).coeff n
  have he : E.LFunction.IsMultiplicative :=
    GPT62RationalEulerMult.elliptic_euler_mult E
  have hone : a 1 = b 1 := by
    change ((E.LFunction 1 : ℤ) : ℂ) =
      (UpperHalfPlane.qExpansion Γ.strictWidthInfty ⇑f).coeff 1
    rw [he.map_one, hf1]
    norm_num
  have hprime : ∀ p : ℕ, p.Prime → a p = b p := hp
  have hall := GPT6CampaignRecurrence.local_mixed_order_uniqueness
    a b Q good hone hprime he_good hf_good he_bad hf_bad
  apply GPT6CampaignEigenform.continuation_from_eigenform_prime_powers E f hf1 hcop
  intro p k hp'
  exact hall p k hp'

#print axioms continuation_from_matching_local_recursions
end GPT6CampaignLocal
