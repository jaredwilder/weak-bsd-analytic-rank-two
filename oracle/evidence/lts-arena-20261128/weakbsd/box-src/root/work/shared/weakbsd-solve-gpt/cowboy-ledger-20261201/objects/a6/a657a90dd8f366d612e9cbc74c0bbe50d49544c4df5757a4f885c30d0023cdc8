import GPT62PrimeToContinuation
import GPT62RationalEulerMult
/-! Elliptic continuation from modular coefficient match on prime powers,
with elliptic Euler multiplicativity discharged. -/
namespace GPT62PrimeToContinuationNoHM
open Complex UpperHalfPlane ModularFormClass
open scoped Real ModularForm
variable {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
variable {F : Type*} [FunLike F UpperHalfPlane ℂ] [CuspFormClass F Γ 2]

theorem continuation_of_modular_prime_power_match
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (f : F)
    (g : ArithmeticFunction ℂ)
    (hg : g.IsMultiplicative)
    (hcoeff : ∀ n : ℕ, g n =
        (UpperHalfPlane.qExpansion Γ.strictWidthInfty ⇑f).coeff n)
    (hpow : ∀ p k : ℕ, p.Prime →
      ((E.LFunction (p^k) : ℤ) : ℂ) = g (p^k)) :
    ∃ L : ℂ → ℂ, HasseWeil.HasAnalyticContinuation E L := by
  have he : (E.LFunction : ArithmeticFunction ℂ).IsMultiplicative :=
    (GPT62RationalEulerMult.elliptic_euler_mult E).intCast
  exact GPT62PrimeToContinuation.continuation_of_matching_prime_powers
    E f g he hg hcoeff hpow

#print axioms continuation_of_modular_prime_power_match
end GPT62PrimeToContinuationNoHM
