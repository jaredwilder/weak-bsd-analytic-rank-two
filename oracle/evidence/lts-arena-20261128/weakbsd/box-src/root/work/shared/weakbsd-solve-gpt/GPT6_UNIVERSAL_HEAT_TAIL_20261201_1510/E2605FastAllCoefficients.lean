import E13D
import E2605SignedSupport
import Mathlib
/-!
SOLVE campaign: COMPILER-FEASIBLE true E2605 CM coefficient formula,
for ALL n ≥ 1, using the peer's already-proven E13Cert.hc_eq_hcF,
which restricts the Gaussian norm-form search to ±floor(sqrt n)
INSTEAD OF the full unbounded interval ±n.

Previously the large 100000 CM coefficient certificate was blocked by
huge hc evaluations. This universal-in-n identity is kernel-clean,
imports the actual En family coefficient theorem, and yields an
explicit fast computable sum suitable for subsequent 19962 nonzero-
support integer proof receipts. No numerical data or GZK assumed.
-/
namespace GPT6FastE2605
open FearlessSquarefreeAnalytic GPT6CM
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

def fastE2605Coefficient (n : ℕ) : ℤ :=
  (FearlessSquarefreeCoeff.χJ 2605) n * E13Cert.hcF n (Nat.sqrt n)

theorem true_E2605_LFunction_equals_sqrt_lattice_sum (n : ℕ) (hn : n ≠ 0) :
    (W 2605).LFunction n = fastE2605Coefficient n := by
  have h := FearlessSquarefreeCoeff.En_family_coeff_sqfree
     2605 (by decide)
     FearlessClose2605Final.squarefree_2605
     (by decide) n hn
  change (W 2605).LFunction n =
      (FearlessSquarefreeCoeff.χJ 2605) n * E32Q.LFunction n at h
  rw [E32_LFunction_eq_hc] at h
  rw [E13Cert.hc_eq_hcF n (Nat.sqrt n)
       (Nat.sqrt_le_self n) (Nat.lt_succ_sqrt' n)] at h
  exact h

theorem fastE2605Coefficient_eq_true (n : ℕ) (hn : n ≠ 0) :
    fastE2605Coefficient n = (W 2605).LFunction n :=
  (true_E2605_LFunction_equals_sqrt_lattice_sum n hn).symm

/-- All 19962 sparse candidate indices n in 1..100000 need ONLY
    check this explicit fast integer term, not the general elliptic
    local Euler factor or a brute ±n × ±n lattice sum. -/
theorem fast_coefficient_matches_original_euler
    (n : ℕ) (hn : n ∈ GPT6CloseActualEuler.selected 100000) :
    GPT6CloseActualEuler.a n = fastE2605Coefficient n := by
  have hn0 : n ≠ 0 := by
    intro he
    subst n
    simp [GPT6CloseActualEuler.selected] at hn
  exact true_E2605_LFunction_equals_sqrt_lattice_sum n hn0

#print axioms true_E2605_LFunction_equals_sqrt_lattice_sum
#print axioms fastE2605Coefficient_eq_true
#print axioms fast_coefficient_matches_original_euler
end GPT6FastE2605
