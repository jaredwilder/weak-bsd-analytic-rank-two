import GPT62PrimePowerBridge
import GPT62ModularityUnconditional
/-! Genuine prime-power-to-continuation bridge for rational elliptic Euler products. -/
namespace GPT62PrimeToContinuation
open Complex UpperHalfPlane ModularFormClass
open scoped Real ModularForm
variable {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
variable {F : Type*} [FunLike F UpperHalfPlane ℂ] [CuspFormClass F Γ 2]

theorem continuation_of_matching_prime_powers
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (f : F)
    (g : ArithmeticFunction ℂ)
    (he : (E.LFunction : ArithmeticFunction ℂ).IsMultiplicative)
    (hg : g.IsMultiplicative)
    (hcoeff : ∀ n : ℕ, g n =
        (UpperHalfPlane.qExpansion Γ.strictWidthInfty ⇑f).coeff n)
    (hpow : ∀ p k : ℕ, p.Prime →
      ((E.LFunction (p^k) : ℤ) : ℂ) = g (p^k)) :
    ∃ L : ℂ → ℂ, HasseWeil.HasAnalyticContinuation E L := by
  let e : ArithmeticFunction ℂ := E.LFunction
  have heq : e = g :=
    GPT62PrimePowerBridge.eq_of_prime_power_eq e g he hg
      (by intro p k hp; exact hpow p k hp)
  apply GPT62ModularityUnconditional.elliptic_continuation_of_full_coeff_match E f
  intro n
  calc
    (((↑) ∘ E.LFunction) : ℕ → ℂ) n = e n := rfl
    _ = g n := congrArg (fun h : ArithmeticFunction ℂ => h n) heq
    _ = (UpperHalfPlane.qExpansion Γ.strictWidthInfty ⇑f).coeff n := hcoeff n

#print axioms continuation_of_matching_prime_powers
end GPT62PrimeToContinuation
