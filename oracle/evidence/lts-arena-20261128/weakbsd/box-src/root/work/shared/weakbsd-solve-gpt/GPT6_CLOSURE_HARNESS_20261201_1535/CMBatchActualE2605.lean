import CMOnePassEnumeration
import Coarse21BSD
/-!
PRODUCTION SPEEDUP: one provably sound executable Gaussian histogram
computes *all* 100000 CM Fourier coefficients together. This avoids
recomputing ~20000 independent sqrt-radius lattice sums.

The 1D formula is retained only for the first 315 tiny indices, while
indices 316..100000 share the SAME bounded lattice enumeration. This is
an exact theorem about the real original elliptic L-function, not an
untrusted external coefficient file.
-/
namespace GPT6CMHistogram
open Finset FearlessSquarefreeAnalytic GPT6CM GPT6CloseActualEuler
open GPT6WitnessBridge GPT6SignedBridge
set_option maxHeartbeats 10000000
set_option maxRecDepth 100000

/-- Executable all-index E2605 coefficient with the same shared CM histogram. -/
def batchE2605Coefficient (n : ℕ) : ℤ :=
  if n < 316 then GPT6FastE2605.fastE2605Coeff1D n
  else (FearlessSquarefreeCoeff.χJ 2605) n *
    (cmHistogramOnePass 100000).getD n 0

/-- Rigorous exact equality of the batched algorithm to EVERY one of the
original first 100000 actual Hasse--Weil L-function coefficients. -/
theorem batch_coefficient_is_original_LFunction
    (n : ℕ) (hn : 1 ≤ n) (hu : n ≤ 100000) :
    (W 2605).LFunction n = batchE2605Coefficient n := by
  by_cases hsmall : n < 316
  · simp only [batchE2605Coefficient, if_pos hsmall]
    exact GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate
      n (by omega)
  · have hlo : 316 ≤ n := by omega
    simp only [batchE2605Coefficient, if_neg hsmall]
    exact actual_E2605_coefficient_from_one_histogram n hlo hu

/-- Coefficient identity on the original supported 100000-term range. -/
theorem batch_coefficients_equal_actual_fourier_on_eligible
    (n : ℕ) (hn : n ∈ eligible 100000) :
    GPT6CloseActualEuler.a n = batchE2605Coefficient n := by
  have hsel : n ∈ GPT6CloseActualEuler.selected 100000 :=
    (Finset.mem_filter.mp hn).1
  have hnonzero : n ≠ 0 := by
    intro h
    subst n
    simp [GPT6CloseActualEuler.selected] at hsel
  have hu : n ≤ 100000 := by
    change n ∈ (Finset.range 100000).image Nat.succ at hsel
    obtain ⟨k,hk,hkn⟩ := Finset.mem_image.mp hsel
    have hk' : k < 100000 := Finset.mem_range.mp hk
    omega
  exact batch_coefficient_is_original_LFunction n (Nat.one_le_iff_ne_zero.mpr hnonzero) hu

/-- All 21 of the original 100000-term signed Fourier lower polynomials
are EXACTLY the fixed single-pass histogram algorithm, rather than
separate 1D scans at each coefficient or any Python-supplied table. -/
theorem actual_E2605_original_21_grid_batch_fourier
    (k : ℕ) :
    (∑ n ∈ GPT6CloseActualEuler.selected 100000,
       GPT6CloseGrid.lowerTerm GPT6CloseActualEuler.a
       FearlessExplicit2605.C (GPT6Adaptive21.node k)
       (GPT6Adaptive21.node (k+1)) n) =
      (∑ n ∈ eligible 100000,
         GPT6SignedBridge.posPart batchE2605Coefficient n *
           (FearlessSeriesBracket.q FearlessExplicit2605.C
             (GPT6Adaptive21.node (k+1)))^n) -
      (∑ n ∈ eligible 100000,
         GPT6SignedBridge.negPart batchE2605Coefficient n *
           (FearlessSeriesBracket.q FearlessExplicit2605.C
             (GPT6Adaptive21.node k))^n) := by
  rw [GPT6CM.actual_E2605_lower_fourier_support_signed]
  have hP :
      (∑ n ∈ eligible 100000,
        GPT6SignedBridge.posPart GPT6CloseActualEuler.a n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
           (GPT6Adaptive21.node (k+1)))^n) =
      (∑ n ∈ eligible 100000,
        GPT6SignedBridge.posPart batchE2605Coefficient n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
           (GPT6Adaptive21.node (k+1)))^n) := by
    apply Finset.sum_congr rfl
    intro n hn
    simp only [GPT6SignedBridge.posPart,
      batch_coefficients_equal_actual_fourier_on_eligible n hn]
  have hN :
      (∑ n ∈ eligible 100000,
        GPT6SignedBridge.negPart GPT6CloseActualEuler.a n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
           (GPT6Adaptive21.node k))^n) =
      (∑ n ∈ eligible 100000,
        GPT6SignedBridge.negPart batchE2605Coefficient n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
           (GPT6Adaptive21.node k))^n) := by
    apply Finset.sum_congr rfl
    intro n hn
    simp only [GPT6SignedBridge.negPart,
      batch_coefficients_equal_actual_fourier_on_eligible n hn]
  rw [hP, hN]

#print axioms batch_coefficient_is_original_LFunction
#print axioms batch_coefficients_equal_actual_fourier_on_eligible
#print axioms actual_E2605_original_21_grid_batch_fourier
end GPT6CMHistogram
