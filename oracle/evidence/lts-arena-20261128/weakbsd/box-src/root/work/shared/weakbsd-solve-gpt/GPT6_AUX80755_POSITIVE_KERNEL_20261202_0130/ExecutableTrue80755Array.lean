import Actual80755OnePassCoefficients
import Mathlib
/-!
PRODUCTION kernel-sound all-802000 Hasse-Weil Fourier coefficient
batch: a SINGLE executable integral CM histogram for 802000 indices,
plus an explicit exact small-index Gaussian sum below sqrt(802000).
The theorem proves this computable integer function agrees with
actual W80755.LFunction for every positive n<=802000.

This is the kernel bridge needed for proof-carrying fixedpoint
arithmetic on the 802000-term auxiliary rank-zero witness.
-/
namespace GPT6Aux80755Pos
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
open FearlessSquarefreeAnalytic

/-- A pure executable integer coefficient. Uses ONE shared Gaussian
histogram array rather than a separate n-dependent lattice traversal
for the 801105 large values. -/
def actual80755Coeff802000 (n:ℕ) : ℤ :=
  FearlessSquarefreeCoeff.χJ 80755 n *
    (if n<895 then hc n
      else (GPT6CMHistogram.cmHistogramOnePass 802000).getD n 0)

/-- This mathematical equality is ACTUAL, not a proxy or a trusted
Python data file. Full correctness for ALL n=1..802000. -/
theorem actual80755Coeff802000_matches_TRUE_HasseWeil (n:ℕ)
    (hn:n≠0) (hnK:n≤802000) :
  (FearlessSquarefreeAnalytic.W 80755).LFunction n =
       actual80755Coeff802000 n := by
  have htwist := GPT62AuxTwist.coeff_odd_squarefree 80755
    (by decide : Odd 80755)
    GPT62AuxTwist.squarefree_80755 (by decide : ¬3∣80755) n hn
  change (FearlessSquarefreeAnalytic.W 80755).LFunction n =
    FearlessSquarefreeCoeff.χJ 80755 n * E32Q.LFunction n at htwist
  rw [htwist,E32_LFunction_eq_hc]
  unfold actual80755Coeff802000
  by_cases hsmall:n<895
  · simp [hsmall]
  · have hs : Nat.sqrt 802000=895 := by decide +kernel
    have hb : Nat.sqrt 802000 ≤ n := by omega
    have he := GPT6Aux80755Pos.true_CM_coefficient_from_onepass_histogram
      802000 n hb hnK
    rw [E32_LFunction_eq_hc] at he
    rw [←he]
    simp [hsmall]

/-- For every entry in the optimized 802000-coefficient finite
certificate, the actual real L-series coefficient IS the executable
integer array entry. Thus finite interval arithmetic can be reflected
in Lean's kernel on a single pure integer fold, not 802000 assumed
coefficient identities. -/
theorem true_aux80755_a_equals_executable_array (k:ℕ)
     (hk:k<802000) :
   GPT62AuxTwist.a k = ((actual80755Coeff802000 (k+1):ℤ):ℝ) := by
  unfold GPT62AuxTwist.a
  rw [actual80755Coeff802000_matches_TRUE_HasseWeil (k+1)
    (by omega) (by omega)]

#print axioms actual80755Coeff802000_matches_TRUE_HasseWeil
#print axioms true_aux80755_a_equals_executable_array
end GPT6Aux80755Pos
