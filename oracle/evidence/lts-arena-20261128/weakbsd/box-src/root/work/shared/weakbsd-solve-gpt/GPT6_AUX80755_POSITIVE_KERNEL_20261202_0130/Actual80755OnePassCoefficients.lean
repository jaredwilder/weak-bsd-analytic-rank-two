import ActualRankZeroRationalCertificate
import CMOnePassEnumeration
import OddSquarefreeCoeff
import Mathlib
/-!
This is the missing TRUE-NUMERICAL-CERTIFICATE kernel bridge:
One shared computable O(K)-time Gaussian lattice ARRAY stores the
actual modular coefficients of the aux twist E80755 for *every*
n in the huge band sqrt(K)≤n≤K, including n divisible by 5,31,521.
No external Python array or speculative numerical formula.

This adapts peer E2605 100k batch proof to ACTUAL E80755, arbitrary K,
leveraging independently proved histogram soundness and odd-squarefree
twist coefficients. It enables 2.4-million coefficient kernel reflection
with one finite integral lattice pass rather than O(K²) reevaluation.
-/
namespace GPT6Aux80755Pos
open FearlessSquarefreeAnalytic GPT6CMHistogram
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

/-- The genuine CM E32 coefficient equals the ONE shared executable
histogram entry on the entire large portion of ANY batch K. -/
theorem true_CM_coefficient_from_onepass_histogram
    (K n:ℕ) (hlo:Nat.sqrt K ≤ n) (hhi:n ≤ K) :
  E32Q.LFunction n = (GPT6CMHistogram.cmHistogramOnePass K).getD n 0 := by
  have hb : n<(Nat.sqrt K+1)^2 :=
    lt_of_le_of_lt hhi (Nat.lt_succ_sqrt' K)
  rw [E32_LFunction_eq_hc,
      E13Cert.hc_eq_hcF n (Nat.sqrt K) hlo hb]
  exact (GPT6CMHistogram.onePass_matches_hcF K n hhi).symm

/-- ACTUAL E80755 Hasse–Weil Fourier coefficients for every n in
sqrt(K)..K, automatically incorporating Jacobi symbol bad primes,
from mathematically verified ONCE generated histogram. -/
theorem actual_E80755_coefficients_entire_batch
    (K n:ℕ) (hlo:Nat.sqrt K ≤ n) (hhi:n ≤ K)
    (hn:n≠0) :
  (FearlessSquarefreeAnalytic.W 80755).LFunction n =
   FearlessSquarefreeCoeff.χJ 80755 n *
     (GPT6CMHistogram.cmHistogramOnePass K).getD n 0 := by
  have h := GPT62AuxTwist.coeff_odd_squarefree 80755
    (by decide) GPT62AuxTwist.squarefree_80755 (by decide) n hn
  change (FearlessSquarefreeAnalytic.W 80755).LFunction n =
    FearlessSquarefreeCoeff.χJ 80755 n * E32Q.LFunction n at h
  rw [h,true_CM_coefficient_from_onepass_histogram K n hlo hhi]

/-- SPECIALIZED 2.4M batch: the actual auxiliary E80755 coefficients
on EVERY n≥1549 arise from ONE executable Gaussian array. Only the
small n<1549 are not included in this shared histogram statement.
-/
theorem actual_E80755_two_point_four_million_coefficient_batch
    (n:ℕ) (hlo:1549≤n) (hhi:n≤2400000) :
  (FearlessSquarefreeAnalytic.W 80755).LFunction n =
   FearlessSquarefreeCoeff.χJ 80755 n *
     (GPT6CMHistogram.cmHistogramOnePass 2400000).getD n 0 := by
  have hs : Nat.sqrt 2400000=1549 := by decide +kernel
  apply actual_E80755_coefficients_entire_batch
    2400000 n (by rwa [hs]) hhi (by omega)

#print axioms true_CM_coefficient_from_onepass_histogram
#print axioms actual_E80755_coefficients_entire_batch
#print axioms actual_E80755_two_point_four_million_coefficient_batch
end GPT6Aux80755Pos
