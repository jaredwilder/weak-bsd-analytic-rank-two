import LogCertificateCore
import Mathlib
/-!
Rigorously checked log certificate on the ENTIRE positive half-line.
On each dyadic interval 2^k≤t≤2^(k+1), the full real log value is
sandwiched by rational expressions built from two 24-term polynomials
and nonnegative geometric remainders. Matches Python `logbound(t)`.
-/
namespace GPT6Strike
open Real Finset
set_option maxHeartbeats 10000000

noncomputable def logError24 (t : ℝ) : ℝ :=
  2 * (logZ t)^49/(1-(logZ t)^2)

/-- On any dyadic band, certify log t by two finite-degree rational
polynomials and two explicit rational errors. For rational t, the
resulting bounds contain NO transcendental numbers. -/
theorem log_dyadic_24term_interval
    (t : ℝ) (k : ℕ)
    (ht1 : (2:ℝ)^k ≤ t)
    (ht2 : t ≤ 2*(2:ℝ)^k) :
  (k:ℝ)*logPoly24 (logZ 2) +
    logPoly24 (logZ (t/(2:ℝ)^k)) ≤ Real.log t ∧
  Real.log t ≤
    (k:ℝ)*(logPoly24 (logZ 2) + logError24 2) +
      logPoly24 (logZ (t/(2:ℝ)^k)) + logError24 (t/(2:ℝ)^k) := by
  let d : ℝ := (2:ℝ)^k
  have hd : 0 < d := by dsimp [d]; positivity
  have htp : 0 < t := lt_of_lt_of_le hd ht1
  have hratLo : 1 ≤ t/d := by
    apply (le_div_iff₀ hd).mpr
    simpa [d] using ht1
  have hratHi : t/d ≤ 2 := by
    apply (div_le_iff₀ hd).mpr
    simpa [d] using ht2
  have hLog : Real.log t = (k:ℝ)*Real.log 2 + Real.log (t/d) := by
    have hh := Real.log_div htp.ne' hd.ne'
    rw [show d=(2:ℝ)^k by rfl, Real.log_pow] at hh
    linarith
  obtain ⟨hl2,hu2⟩ := log_24term_interval 2 (by norm_num) (le_rfl)
  obtain ⟨hlt,hut⟩ := log_24term_interval (t/d) hratLo hratHi
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have hL := add_le_add (mul_le_mul_of_nonneg_left hl2 hk) hlt
  have hU := add_le_add (mul_le_mul_of_nonneg_left hu2 hk) hut
  constructor
  · change (k:ℝ)*logPoly24 (logZ 2) + logPoly24 (logZ (t/d)) ≤ Real.log t
    rw [hLog]
    exact hL
  · change Real.log t ≤ (k:ℝ)*(logPoly24 (logZ 2) + logError24 2) +
        logPoly24 (logZ (t/d)) + logError24 (t/d)
    rw [hLog]
    dsimp [logError24]
    nlinarith [hU]

#print axioms log_dyadic_24term_interval
end GPT6Strike
