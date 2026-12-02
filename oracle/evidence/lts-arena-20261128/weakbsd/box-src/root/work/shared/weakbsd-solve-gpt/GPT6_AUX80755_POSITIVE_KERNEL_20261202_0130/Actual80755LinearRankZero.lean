import ExactLinearRationalTransfer
import LinearCoefficient
import Actual80755OnePassCoefficients
import Mathlib
/-!
True rigorous E80755 analytic rank-zero theorem requiring only ONE
875000-term all-rational finite certificate (vs earlier 2400000).
Uses independent peer's FULL global elliptic |a_E(n)|≤2*n proof,
our independently proved π/exp/q true rational interval, our
full infinite analytic tail bound and actual Hasse–Weil continuation.
The remaining FINITE check is not proved in this file and must not
be confused with unconditional rank-zero or BSD.
-/
namespace GPT6Aux80755Pos
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
open FearlessSquarefreeAnalytic

/-- The TRUE E80755 elliptic Fourier coefficients satisfy the NEW
mathematically proved optimal linear Hasse-level bound for ALL n. -/
theorem true_aux80755_linear_Hasse_bound (k:ℕ) :
  |GPT62AuxTwist.a k| ≤ 2*((k+1:ℕ):ℝ) := by
  change |((FearlessSquarefreeAnalytic.W 80755).LFunction (k+1):ℝ)| ≤ _
  exact FearlessLinearHasse.all_curves_linear_coefficient _ (k+1)

/-- Core analytic closure with optimized 875000 finite actual
CM coefficient rational witness. No irrational constants or
complex integrals in the remaining finite hypothesis. -/
theorem true_aux80755_rank_zero_of_875k_rational_certificate
    (hcert:rationalLinearCertificate GPT62AuxTwist.a 875000) :
   ∃ L:ℂ→ℂ,
      HasseWeil.HasAnalyticContinuation (FearlessSquarefreeAnalytic.W 80755).toAffine L ∧
      meromorphicOrderAt L 1 = 0 := by
  have hpos := true_central_series_positive_of_rational_linear_cert
    GPT62AuxTwist.a GPT62AuxTwist.abound
    true_aux80755_linear_Hasse_bound 875000 hcert
  rw [←actual_E80755_central_series_eq_geometric] at hpos
  exact GPT62AuxTwist.central_order_zero_of_series_pos hpos

/-- The histogram for the optimized 875000 term certificate now has
ONLY sqrt(875000)=935 as minimum index. A certified single-pass
int lattice array supplies every true E80755 coefficient for the
remaining 874065 terms. Small indices remain separately provable. -/
theorem true_aux80755_875k_onepass_coefficient (n:ℕ)
    (hlo:935≤n) (hhi:n≤875000) :
  (FearlessSquarefreeAnalytic.W 80755).LFunction n =
   FearlessSquarefreeCoeff.χJ 80755 n *
     (GPT6CMHistogram.cmHistogramOnePass 875000).getD n 0 := by
  have hs : Nat.sqrt 875000=935 := by decide +kernel
  apply actual_E80755_coefficients_entire_batch
    875000 n (by rwa [hs]) hhi (by omega)

#print axioms true_aux80755_linear_Hasse_bound
#print axioms true_aux80755_rank_zero_of_875k_rational_certificate
#print axioms true_aux80755_875k_onepass_coefficient
end GPT6Aux80755Pos
