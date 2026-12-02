import TrueCM31AdicDiscriminantUnit
import Mathlib
/-!
Native completion Valued.v root-value proof. The actual original
integral discriminant is a nonzero v-adic UNIT uniformly for every
Kolyvagin p≡11 mod372, i.e. Valued.v Δ=1 in actual completed field,
not only a real-valued norm identity.
-/
namespace GPT6CM31TrueMaximalOrderBridge
open IsDedekindDomain
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
local instance : Fact (∀ r:ℚ,r^2 ≠ (-31:ℚ)+0*r) :=
  ⟨fun r h => by nlinarith [sq_nonneg r]⟩

/-- The actual value-group unit at true height-one p-adic completion. -/
theorem true_CM31_E2605_delta_TRUE_COMPLETED_VALUATION_ONE
    (p:ℕ)(hp:p.Prime)(hm:p≡11[MOD372]) :
  let v := true_E2605_Kolyvagin_height_one_prime p hp hm
  let x : v.adicCompletion K :=
      (NumberField.FinitePlace.embedding v)
        (algebraMap OK K E2605DeltaOK)
  Valued.v x=1 := by
  dsimp
  let v := true_E2605_Kolyvagin_height_one_prime p hp hm
  let x : v.adicCompletion K := (NumberField.FinitePlace.embedding v)
          (algebraMap OK K E2605DeltaOK)
  have hn : ‖x‖ = 1 :=
    true_CM31_E2605_original_delta_adic_norm_ONE p hp hm
  rw [NumberField.FinitePlace.norm_def v x] at hn
  have hn2 : (WithZeroMulInt.toNNReal (NumberField.HeightOneSpectrum.absNorm_ne_zero v)
      (Valued.v x):ℝ)=1 := by
    simpa using hn
  exact (WithZeroMulInt.toNNReal_eq_one_iff (Valued.v x)
    (NumberField.HeightOneSpectrum.absNorm_ne_zero v)
    (ne_of_gt (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v))).mp
      (by exact_mod_cast hn2)

#print axioms true_CM31_E2605_delta_TRUE_COMPLETED_VALUATION_ONE
end GPT6CM31TrueMaximalOrderBridge
