import Hecke7ActualLogCoeff
import Mathlib
/-!
MAIN ACTUAL E2605 FULL HECKE p=7 LOGARITHM THEOREM.
Unlike a conditional generic F-series lemma, the coefficients are
WeierstrassCurve.LFunction genuine from actual E2605. This proves
the full analytic 7-neighbor elliptic logarithm cancellation on |q|<1.
No approximation or algebraic-rank/GZ premise.
-/
namespace GPT6HardTrace
open Complex GPT6HardGZK
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

/-- The actual original E2605 q-log is exactly the power series
whose n-th coefficient is true a_n/n, with n=0 treated as zero. -/
theorem actual_E2605_eichler_log_eq_nat_series
    (q:ℂ) (hq:‖q‖<1) :
  GPT6HardGZK.exactEichlerLog (FearlessSquarefreeAnalytic.W 2605) q =
  ∑' n:ℕ, logc n*q^n := by
  have hshift := GPT6HardGZK.exactEichlerLog_summable
    (FearlessSquarefreeAnalytic.W 2605) q hq
  have hs : Summable (fun n:ℕ => logc n*q^n) := by
    apply (summable_nat_add_iff 1).mp
    simpa [logc,a,Nat.cast_add] using hshift
  rw [hs.tsum_eq_zero_add]
  have hzero : logc 0*q^0=0 := by simp [logc]
  rw [hzero,zero_add]
  unfold GPT6HardGZK.exactEichlerLog
  apply tsum_congr
  intro k
  simp [logc,a,Nat.cast_add]

/-- The original curve logarithmic Fourier series has *absolute*
convergence at every 7th-root translate in the unit q disk. -/
theorem actual_E2605_logc_summable (q:ℂ) (hq:‖q‖<1) :
    Summable (fun n:ℕ=>logc n*q^n) := by
  have hshift := GPT6HardGZK.exactEichlerLog_summable
    (FearlessSquarefreeAnalytic.W 2605) q hq
  apply (summable_nat_add_iff 1).mp
  simpa [logc,a,Nat.cast_add] using hshift

/-- The true analytic E2605 elliptic logarithm satisfies the
unconditional Hecke-7 eigenvalue-zero identity for EVERY complex q
inside the unit disk, for ALL seven translated q-log series. -/
theorem actual_E2605_Hecke7_logarithm_qseries
      (q:ℂ) (hq:‖q‖<1) :
 (∑ b:ZMod 7,
    GPT6HardGZK.exactEichlerLog (FearlessSquarefreeAnalytic.W 2605)
      (q*ZMod.stdAddChar b)) +
   GPT6HardGZK.exactEichlerLog (FearlessSquarefreeAnalytic.W 2605)
     (q^49) = 0 := by
  have hunit (b:ZMod 7) : ‖q*ZMod.stdAddChar b‖<1 := by
    rw [norm_mul]
    have he:‖ZMod.stdAddChar b‖=1 := by
      rw [ZMod.stdAddChar_apply,Circle.norm_coe]
    rw [he,mul_one]
    exact hq
  have hpower : ‖q^49‖<1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have hh := exact_hecke7_full_infinite_qseries logc q
      true_E2605_log_coeff_seven_recursion
      (fun b=> actual_E2605_logc_summable _ (hunit b))
  have hsumEq :
      (∑ b:ZMod 7,
        GPT6HardGZK.exactEichlerLog (FearlessSquarefreeAnalytic.W 2605)
          (q*ZMod.stdAddChar b)) =
      ∑ b:ZMod 7, ∑' n:ℕ, logc n*(q*ZMod.stdAddChar b)^n := by
        apply Finset.sum_congr rfl
        intro b hb
        exact actual_E2605_eichler_log_eq_nat_series _ (hunit b)
  rw [hsumEq, actual_E2605_eichler_log_eq_nat_series (q^49) hpower]
  exact hh

#print axioms actual_E2605_eichler_log_eq_nat_series
#print axioms actual_E2605_logc_summable
#print axioms actual_E2605_Hecke7_logarithm_qseries
end GPT6HardTrace
