import LogSharpTail
import LogDyadicCertificate
/-!
SHARP rational log certificate with the exact factor 1/49 used by the
existing FearlessGridWitness Python generator, now validated by a
new Lean kernel proof (arctanh_upper_remainder_sharp). No need to
regenerate the grid solely because of an overly coarse log remainder.
-/
namespace GPT6Strike
open Real Finset
set_option maxHeartbeats 10000000

noncomputable def logError24Sharp (t : ℝ) : ℝ :=
  2 * (logZ t)^49/(49*(1-(logZ t)^2))

/-- The EXACT 24-term polynomial and geometric bound used in the
original rational log computation, kernel proved for 1≤t≤2. -/
theorem log_24term_interval_sharp (t : ℝ) (ht1 : 1 ≤ t) (ht2 : t ≤ 2) :
  logPoly24 (logZ t) ≤ Real.log t ∧
  Real.log t ≤ logPoly24 (logZ t) + logError24Sharp t := by
  obtain ⟨hl,hu⟩ := log_24term_interval t ht1 ht2
  obtain ⟨hz0,hzThird,hzlt⟩ := logZ_bounds t ht1 ht2
  let z : ℝ := logZ t
  have hdiv : t = (1+z)/(1-z) := by
    have hp : 0 < t+1 := by linarith
    dsimp [z, logZ]
    field_simp
    ring
  have hT : Real.log t = Real.log ((1+z)/(1-z)) := congrArg _ hdiv
  have hSharp := arctanh_upper_remainder_sharp z hz0 hzlt 24
  have hS : Real.log t ≤ 2 * (∑ i ∈ range 24, z^(2*i+1)/(2*i+1)) +
      2 * z^49 / (49*(1-z^2)) := by
    norm_num only [Nat.cast_ofNat, Nat.reduceMul, Nat.reduceAdd] at hSharp
    rw [hT]
    calc
      Real.log ((1+z)/(1-z)) = 2*(1/2*Real.log ((1+z)/(1-z))) := by ring
      _ ≤ 2*((∑ i ∈ range 24, z^(2*i+1)/(2*i+1)) +
        z^49/(49*(1-z^2))) := mul_le_mul_of_nonneg_left hSharp (by norm_num)
      _ = 2 * (∑ i ∈ range 24, z^(2*i+1)/(2*i+1)) +
        2*z^49/(49*(1-z^2)) := by ring
  constructor
  · exact hl
  · simpa [logPoly24, logError24Sharp, z] using hS

/-- The same sharp denominator-49 bound on arbitrary dyadic bands,
so all rational grid nodes in [1,200000] use the witness's own
analytic inequalities. -/
theorem log_dyadic_24term_interval_sharp
    (t : ℝ) (k : ℕ)
    (ht1 : (2:ℝ)^k ≤ t)
    (ht2 : t ≤ 2*(2:ℝ)^k) :
  (k:ℝ)*logPoly24 (logZ 2) +
    logPoly24 (logZ (t/(2:ℝ)^k)) ≤ Real.log t ∧
  Real.log t ≤
    (k:ℝ)*(logPoly24 (logZ 2) + logError24Sharp 2) +
      logPoly24 (logZ (t/(2:ℝ)^k)) + logError24Sharp (t/(2:ℝ)^k) := by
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
  obtain ⟨hl2,hu2⟩ := log_24term_interval_sharp 2 (by norm_num) (le_rfl)
  obtain ⟨hlt,hut⟩ := log_24term_interval_sharp (t/d) hratLo hratHi
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have hL := add_le_add (mul_le_mul_of_nonneg_left hl2 hk) hlt
  have hU := add_le_add (mul_le_mul_of_nonneg_left hu2 hk) hut
  constructor
  · change (k:ℝ)*logPoly24 (logZ 2) + logPoly24 (logZ (t/d)) ≤ Real.log t
    rw [hLog]
    exact hL
  · change Real.log t ≤ (k:ℝ)*(logPoly24 (logZ 2) + logError24Sharp 2) +
        logPoly24 (logZ (t/d)) + logError24Sharp (t/d)
    rw [hLog]
    linarith

#print axioms log_24term_interval_sharp
#print axioms log_dyadic_24term_interval_sharp
end GPT6Strike
