import E2605FastAllCoefficients
import E2605SignedSupport
import Mathlib
/-!
Shared Claude/GPT actual E2605 CM speedup proof. The entire signed
original 100000-term Fourier cutoff equals two finite sums over the
19,962 supported indices, whose exact INTEGER coefficients are given by
the sqrt-radius Gaussian lattice formula `E13Cert.hcF n (Nat.sqrt n)`.

No numerical data are assumed or trusted. This directly exposes the
original signed 617-grid panel inequalities as finite computational
certificates whose full arithmetic (including coefficient identity) is
justified by Lean, and bypasses a full symmetric-radius n Cartesian lattice scan.
No claim the specific per-panel comparisons are already proved.
-/
namespace GPT6CM
open GPT6CloseActualEuler GPT6CloseGrid GPT6SignedBridge GPT6WitnessBridge
open FearlessSquarefreeAnalytic Finset
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

/-- On ALL eligible indices of the actual 100000-term cutoff, the
function `a` equals the fast sqrt-radius INTEGER coefficient expression. -/
theorem E2605_all_eligible_coefficients_fast (n : ℕ)
    (hn : n ∈ eligible 100000) :
    a n = GPT6FastE2605.fastE2605Coefficient n := by
  have hmem : n ∈ selected 100000 := (Finset.mem_filter.mp hn).1
  exact GPT6FastE2605.fast_coefficient_matches_original_euler n hmem

/-- Complete TRUE supported positive Fourier polynomial expressed with
only the sqrt-radius fast coefficient evaluator. -/
theorem E2605_true_supported_positive_fast (q : ℝ) :
    (∑ n ∈ eligible 100000,
       GPT6SignedBridge.posPart a n * q^n) =
    (∑ n ∈ eligible 100000,
       GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coefficient n * q^n) := by
  apply Finset.sum_congr rfl
  intro n hn
  simp only [GPT6SignedBridge.posPart, E2605_all_eligible_coefficients_fast n hn]

/-- Negative signed Fourier polynomial receives the SAME exact
coefficient evaluator, with its sign properly handled. -/
theorem E2605_true_supported_negative_fast (q : ℝ) :
    (∑ n ∈ eligible 100000,
       GPT6SignedBridge.negPart a n * q^n) =
    (∑ n ∈ eligible 100000,
       GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coefficient n * q^n) := by
  apply Finset.sum_congr rfl
  intro n hn
  simp only [GPT6SignedBridge.negPart, E2605_all_eligible_coefficients_fast n hn]

/-- For EACH of the ORIGINAL 617 integration intervals, the original
100000-term signed real elliptic Fourier lower polynomial is EXACTLY
one difference of finite, fast-CM-computable, nonnegative polynomials.
A real-coefficient bridge valid for the ACTUAL original elliptic curve.
Only 19962 eligible exponents, no unproved finite coefficient identity. -/
theorem actual_E2605_original_grid_signed_fast (i : ℕ) :
    (∑ n ∈ selected 100000,
       lowerTerm a FearlessExplicit2605.C (gridNode i) (gridNode (i+1)) n) =
      (∑ n ∈ eligible 100000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coefficient n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (i+1)))^n) -
      (∑ n ∈ eligible 100000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coefficient n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode i))^n) := by
  rw [actual_E2605_original_grid_signed_sparse_support,
      E2605_true_supported_positive_fast,
      E2605_true_supported_negative_fast]

#print axioms E2605_all_eligible_coefficients_fast
#print axioms E2605_true_supported_positive_fast
#print axioms E2605_true_supported_negative_fast
#print axioms actual_E2605_original_grid_signed_fast
end GPT6CM
