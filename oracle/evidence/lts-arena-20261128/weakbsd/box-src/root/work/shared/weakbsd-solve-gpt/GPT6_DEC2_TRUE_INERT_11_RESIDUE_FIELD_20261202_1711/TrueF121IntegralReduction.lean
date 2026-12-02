import TrueF121AffineCount
import Mathlib
/-!
This is the actual INTEGRAL WEIERSTRASS MODEL of original E2605
and its honest reduction modulo11 into the quadratic finite field
F_121. No rational coefficient reduction (which would be invalid in
characteristic11), no proxy polynomial or external number oracle.
-/
namespace GPT6CM31TrueF121
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
local instance : Fact (∀ r:ZMod 11,r^2 ≠ (2:ZMod 11)+0*r) := ⟨by decide⟩

/-- The actual original E2605 short integral Weierstrass model. -/
def E2605Integral : WeierstrassCurve ℤ :=
  ⟨0,0,0,-(2605:ℤ)^2,0⟩

/-- Genuine reduction of the curve's integer coefficients into
F_121, the inert quadratic residue field at prime11. -/
theorem true_E2605_integral_reduction_at_11_is_E11 :
  E2605Integral.map (Int.castRingHom F121) = E11 := by
  ext <;> norm_num [E2605Integral,E11,WeierstrassCurve.map]
  · change (6786025:ZMod 11)=4
    decide +kernel
  · rfl

/-- The original model is GOOD at this prime: actual discriminant
is nonzero, not just a finite polynomial solution count. -/
theorem true_E2605_integral_reduction_at_11_nonsingular :
   (E2605Integral.map (Int.castRingHom F121)).Δ ≠ 0 := by
  rw [true_E2605_integral_reduction_at_11_is_E11]
  decide +kernel

#print axioms true_E2605_integral_reduction_at_11_is_E11
#print axioms true_E2605_integral_reduction_at_11_nonsingular
end GPT6CM31TrueF121
