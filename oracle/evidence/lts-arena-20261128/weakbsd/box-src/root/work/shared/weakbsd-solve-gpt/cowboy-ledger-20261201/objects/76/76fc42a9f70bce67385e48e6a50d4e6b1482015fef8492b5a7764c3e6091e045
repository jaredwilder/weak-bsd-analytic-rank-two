import Mathlib
/-! Genuine positive and negative controls for prime-power matching certificates. -/
namespace GPT62PrimePowerControls
open ArithmeticFunction

theorem positive_control :
    ∀ p k : ℕ, p.Prime →
      (1 : ArithmeticFunction ℂ) (p^k) =
      (1 : ArithmeticFunction ℂ) (p^k) := by
  intro p k hp
  rfl

theorem negative_control :
    ¬∀ p k : ℕ, p.Prime →
      (1 : ArithmeticFunction ℂ) (p^k) =
      (ArithmeticFunction.zeta : ArithmeticFunction ℂ) (p^k) := by
  intro h
  have he := h 2 1 Nat.prime_two
  norm_num [ArithmeticFunction.zeta, ArithmeticFunction.natToArithmeticFunction, ArithmeticFunction.one_apply_ne] at he

#print axioms positive_control
#print axioms negative_control
end GPT62PrimePowerControls
