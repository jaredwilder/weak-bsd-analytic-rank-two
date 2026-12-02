import E2605BadPrimeSupport
import SignedFourierSplit
import GridRowsCorrespondence
import Mathlib
/-!
Full original E2605 finite cutoff is EXACTLY a signed sum of two positive
polynomials on the supported residue/coprime exponent set:
  A_K = {1<=n<=K | n=1 (mod 4), 5∤n, 521∤n}.

The Fourier coefficients are the original true W2605.LFunction, not a
sparse proxy. This is a ready-made kernel bridge for the 617-panel code,
removing 80.038% of its expensive coefficients by symbolic mathematical
support rather than enumerating zeros.
-/
namespace GPT6CM
open GPT6CloseActualEuler GPT6CloseGrid GPT6SignedBridge GPT6WitnessBridge
open FearlessSquarefreeAnalytic Finset
set_option maxHeartbeats 10000000

noncomputable def eligible (K : ℕ) : Finset ℕ :=
  (selected K).filter (fun n => allowableExponent n)

/-- Exact, nonapproximate signed E2605 lower Fourier sum; SAME original
selected (100000) and upper/lower endpoints as the rank-three witness. -/
theorem actual_E2605_lower_fourier_support_signed
    (K : ℕ) (c t0 t1 : ℝ) :
    (∑ n ∈ selected K, lowerTerm a c t0 t1 n) =
      (∑ n ∈ eligible K, GPT6SignedBridge.posPart a n *
        (FearlessSeriesBracket.q c t1)^n) -
      (∑ n ∈ eligible K, GPT6SignedBridge.negPart a n *
        (FearlessSeriesBracket.q c t0)^n) := by
  rw [E2605_selected_lowerTerm_reduce_to_allowable]
  exact signed_lowerSum_as_two_nonnegative_polynomials a (eligible K) c t0 t1

/-- The ORIGINAL 617 E2605 panels, all their true Fourier coefficients,
no sign shortcuts and no interval loss. The sole unproved part in other
lanes is checking the actual magnitude bounds for these supported sums. -/
theorem actual_E2605_original_grid_signed_sparse_support
    (i : ℕ) :
    (∑ n ∈ selected 100000,
       lowerTerm a FearlessExplicit2605.C (gridNode i) (gridNode (i+1)) n) =
      (∑ n ∈ eligible 100000, GPT6SignedBridge.posPart a n *
        (FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (i+1)))^n) -
      (∑ n ∈ eligible 100000, GPT6SignedBridge.negPart a n *
        (FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode i))^n) := by
  exact actual_E2605_lower_fourier_support_signed 100000
    FearlessExplicit2605.C (gridNode i) (gridNode (i+1))

#print axioms actual_E2605_lower_fourier_support_signed
#print axioms actual_E2605_original_grid_signed_sparse_support
end GPT6CM
