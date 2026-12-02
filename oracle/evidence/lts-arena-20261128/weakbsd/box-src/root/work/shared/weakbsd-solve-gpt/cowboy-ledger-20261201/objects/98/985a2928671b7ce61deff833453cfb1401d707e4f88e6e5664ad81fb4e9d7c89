import FormalConjectures.Millennium.BSD
import Mathlib
/-!
SOLVE campaign: independent arithmetic reality of the elliptic
Dirichlet series on the real axis. The first stage proves this for
every real coefficient sequence without assuming convergence.
-/
namespace GPT6Campaign
open Complex

theorem real_coeff_LSeries_real_axis
    (a : ℕ → ℂ)
    (ha : ∀ n : ℕ, star (a n) = a n) (x : ℝ) :
    star (LSeries a (x : ℂ)) = LSeries a (x : ℂ) := by
  have ht (n : ℕ) :
      star (LSeries.term a (x : ℂ) n) =
        LSeries.term a (x : ℂ) n := by
    by_cases hn : n = 0
    · subst n
      simp
    · rw [LSeries.term_of_ne_zero hn]
      have hcpow :
          (n : ℂ) ^ (x : ℂ) = (( (n : ℝ) ^ x : ℝ) : ℂ) := by
        simpa using
          (Complex.ofReal_cpow (show 0 ≤ (n:ℝ) by positivity) x).symm
      simp [ha n, hcpow] 
  change (starRingEnd ℂ) (LSeries a (x : ℂ)) = LSeries a (x : ℂ)
  rw [LSeries, Complex.conj_tsum]
  exact tsum_congr ht

#print axioms real_coeff_LSeries_real_axis
end GPT6Campaign
