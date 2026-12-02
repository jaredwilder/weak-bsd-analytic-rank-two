import ShortGridIntegral71679
import E2605OneDimSupported
import E2605SignedSupport
import Mathlib
/-!
SOLVE campaign: universal cutoff parameter K. This removes the
hardwired 100000 assumption from all true signed CM coefficient
polynomials, allowing any shorter cutoff justified by the NEW
linear Fourier-series tail certificate. Axiom-audited exact all-K
coefficient/source match; no table trusted.
-/
namespace GPT6FastHarness
open GPT6CloseActualEuler GPT6CloseGrid GPT6SignedBridge GPT6CM
open FearlessSquarefreeAnalytic Finset
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

theorem E2605_fast_coefficient_for_any_selected_cutoff
    (K n : ℕ) (hn:n∈GPT6CM.eligible K) :
    GPT6CloseActualEuler.a n = GPT6FastE2605.fastE2605Coeff1D n := by
  have hh : n ∈ selected K := (Finset.mem_filter.mp hn).1
  have hn0 : n ≠ 0 := by
    intro he
    subst n
    simp [selected] at hh
  exact GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate n hn0

theorem E2605_signed_lower_fourier_fast_all_cutoffs
    (K:ℕ) (c t0 t1:ℝ) :
    (∑ n ∈ selected K,
      lowerTerm a c t0 t1 n) =
    (∑ n ∈ GPT6CM.eligible K,
      GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
      (FearlessSeriesBracket.q c t1)^n) -
    (∑ n ∈ GPT6CM.eligible K,
      GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
      (FearlessSeriesBracket.q c t0)^n) := by
  rw [GPT6CM.actual_E2605_lower_fourier_support_signed]
  have hpos (q:ℝ) :
      (∑ n ∈ GPT6CM.eligible K,
        GPT6SignedBridge.posPart a n * q^n) =
      (∑ n ∈ GPT6CM.eligible K,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n * q^n) := by
    apply Finset.sum_congr rfl
    intro n hn
    simp only [GPT6SignedBridge.posPart,
      E2605_fast_coefficient_for_any_selected_cutoff K n hn]
  have hneg (q:ℝ) :
      (∑ n ∈ GPT6CM.eligible K,
        GPT6SignedBridge.negPart a n * q^n) =
      (∑ n ∈ GPT6CM.eligible K,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n * q^n) := by
    apply Finset.sum_congr rfl
    intro n hn
    simp only [GPT6SignedBridge.negPart,
      E2605_fast_coefficient_for_any_selected_cutoff K n hn]
  rw [hpos,hneg]

#print axioms E2605_fast_coefficient_for_any_selected_cutoff
#print axioms E2605_signed_lower_fourier_fast_all_cutoffs
end GPT6FastHarness
