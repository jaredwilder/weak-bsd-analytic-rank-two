import FormalConjectures.Millennium.BSD
import Mathlib
/-! Elliptic Euler coefficient at zero (arithmetic function convention). -/
namespace GPT62EulerZero
theorem elliptic_coeff_zero {K : Type*} [Field K] [NumberField K]
    (E : WeierstrassCurve K) :
    (((↑) ∘ E.LFunction) : ℕ → ℂ) 0 = 0 := by
  change ((E.LFunction 0 : ℤ) : ℂ) = 0
  simp
#print axioms elliptic_coeff_zero
end GPT62EulerZero
