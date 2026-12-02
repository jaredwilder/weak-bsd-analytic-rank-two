import LinearCMFourierTail
import GeometricTailMono
import Mathlib
/-!
SOLVE E2605 hard wall: reduce an infinite signed Fourier-tail bound on
EVERY point in EACH cell to ONE exact rational inequality at the LEFT
endpoint. Unlike global K=25k bound, this supports K=5k with 448-cell
variable errors. True analytic geometric-linear tail monotonicity.
-/
namespace GPT6HardClose
open GPT6FastHarness FearlessSeriesBracket
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

theorem linearTail_monotone_q
    (N : ℕ) (r s : ℝ) (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < 1) :
    GPT6FastHarness.linearTail r N ≤
      GPT6FastHarness.linearTail s N := by
  have hs0 : 0 ≤ s := hr.trans hrs
  have hrden : 0 < 1-r := by linarith
  have hsden : 0 < 1-s := by linarith
  have hA : (N:ℝ)/(1-r) ≤ (N:ℝ)/(1-s) := by
    apply (div_le_div_iff₀ hrden hsden).mpr
    nlinarith
  have hB : r/(1-r)^2 ≤ s/(1-s)^2 := by
    apply (div_le_div_iff₀ (pow_pos hrden 2) (pow_pos hsden 2)).mpr
    have hh : (1-s)^2 ≤ (1-r)^2 :=
      (pow_le_pow_left₀ hsden.le (by linarith) 2)
    nlinarith [mul_nonneg (sub_nonneg.mpr hrs) (pow_nonneg hrden.le 2)]
  have hInner : (N:ℝ)/(1-r)+r/(1-r)^2 ≤
        (N:ℝ)/(1-s)+s/(1-s)^2 := add_le_add hA hB
  have hInner0 : 0 ≤ (N:ℝ)/(1-r)+r/(1-r)^2 := by positivity
  have hPow : r^N ≤ s^N := pow_le_pow_left₀ hr hrs N
  unfold GPT6FastHarness.linearTail
  gcongr

theorem linearTail_antitone_time
    (c:ℝ) (hc : 0 < c) (N:ℕ)
    (t u:ℝ) (htu:t≤u) (ht : 0 < t) :
    GPT6FastHarness.linearTail (q c u) N ≤
      GPT6FastHarness.linearTail (q c t) N := by
  have hq : q c u ≤ q c t := by
    unfold q
    apply Real.exp_le_exp.mpr
    exact neg_le_neg (mul_le_mul_of_nonneg_left htu hc.le)
  have htq : q c t < 1 := by
    unfold q
    rw [←Real.exp_zero]
    exact Real.exp_lt_exp.mpr (neg_lt_zero.mpr (mul_pos hc ht))
  exact linearTail_monotone_q N _ _ (Real.exp_pos _).le hq htq

#print axioms linearTail_monotone_q
#print axioms linearTail_antitone_time
end GPT6HardClose
