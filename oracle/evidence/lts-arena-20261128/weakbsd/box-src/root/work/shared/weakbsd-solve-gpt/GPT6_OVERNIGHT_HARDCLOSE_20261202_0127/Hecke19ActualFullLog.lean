import Hecke19ActualLogCoeff
import Hecke7ActualFullLog
import UniversalInertHecke
import Mathlib
namespace GPT6HardTrace
open Complex GPT6HardGZK
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
/-- The true analytic E2605 elliptic logarithm satisfies the
unconditional Hecke-19 eigenvalue-zero identity for EVERY complex q
inside the unit disk, for ALL nineteen translated q-log series. -/
theorem actual_E2605_Hecke19_logarithm_qseries
      (q:ℂ) (hq:‖q‖<1) :
 (∑ b:ZMod 19,
    GPT6HardGZK.exactEichlerLog (FearlessSquarefreeAnalytic.W 2605)
      (q*ZMod.stdAddChar b)) +
   GPT6HardGZK.exactEichlerLog (FearlessSquarefreeAnalytic.W 2605)
     (q^361) = 0 := by
  have hunit (b:ZMod 19) : ‖q*ZMod.stdAddChar b‖<1 := by
    rw [norm_mul]
    have he:‖ZMod.stdAddChar b‖=1 := by
      rw [ZMod.stdAddChar_apply,Circle.norm_coe]
    rw [he,mul_one]
    exact hq
  have hpower : ‖q^361‖<1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have hh := GPT6OvernightUniversalHecke.exact_inert_hecke_full_infinite_qseries 19 (by norm_num) logc q
      true_E2605_log_coeff_nineteen_recursion
      (fun b=> actual_E2605_logc_summable _ (hunit b))
  have hsumEq :
      (∑ b:ZMod 19,
        GPT6HardGZK.exactEichlerLog (FearlessSquarefreeAnalytic.W 2605)
          (q*ZMod.stdAddChar b)) =
      ∑ b:ZMod 19, ∑' n:ℕ, logc n*(q*ZMod.stdAddChar b)^n := by
        apply Finset.sum_congr rfl
        intro b hb
        exact actual_E2605_eichler_log_eq_nat_series _ (hunit b)
  rw [hsumEq, actual_E2605_eichler_log_eq_nat_series (q^361) hpower]
  exact hh


#print axioms actual_E2605_Hecke19_logarithm_qseries
end GPT6HardTrace
