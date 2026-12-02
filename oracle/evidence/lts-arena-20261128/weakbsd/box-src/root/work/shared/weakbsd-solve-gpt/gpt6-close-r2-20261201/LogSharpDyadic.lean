import LogSharpTailFresh
import Mathlib
/-!
Collaboration follow-on: exact 1/49 logarithmic remainder for all
dyadic grid nodes, matching the interval certificate's arctanh-series
bound. The sharp arctanh core belongs to the GPT6Strike team;
this lane fixed the final algebraic step and wires it to intervals.
No sorry and no numerical assumptions.
-/
namespace GPT6Strike
open Real Finset
set_option maxHeartbeats 10000000

noncomputable def logError24Sharp (t : ℝ) : ℝ :=
  2 * (logZ t)^49 / (49 * (1-(logZ t)^2))

theorem log_24term_sharp_interval (t : ℝ)
    (ht1 : 1 ≤ t) (ht2 : t ≤ 2) :
    logPoly24 (logZ t) ≤ Real.log t ∧
    Real.log t ≤ logPoly24 (logZ t) +
      logError24Sharp t := by
  obtain ⟨hz0,hzThird,hzlt⟩ := logZ_bounds t ht1 ht2
  have htpos : 0 < t+1 := by linarith
  have heq : t = (1+logZ t)/(1-logZ t) := by
    have hden : 1-logZ t ≠ 0 := by
      unfold logZ
      have h : (t-1)/(t+1) < 1 := by
        apply (div_lt_iff₀ htpos).mpr
        linarith
      linarith
    unfold logZ at *
    field_simp
    ring
  have hlog : Real.log ((1+logZ t)/(1-logZ t))=Real.log t :=
    congrArg Real.log heq.symm
  have hl := (log_24term_interval t ht1 ht2).1
  have hhi := arctanh_upper_remainder_sharp (logZ t) hz0 hzlt 24
  change 1/2*Real.log ((1+logZ t)/(1-logZ t)) ≤
    (∑ i ∈ Finset.range 24, (logZ t)^(2*i+1)/(2*i+1)) +
      (logZ t)^(2*24+1)/((2*24+1)*(1-(logZ t)^2)) at hhi
  rw [hlog] at hhi
  norm_num at hhi
  constructor
  · exact hl
  · unfold logPoly24 logError24Sharp
    calc
      Real.log t = 2*(1/2*Real.log t) := by ring
      _ ≤ 2*((∑ i ∈ Finset.range 24, (logZ t)^(2*i+1)/(2*i+1)) +
          (logZ t)^49/(49*(1-(logZ t)^2))) :=
        mul_le_mul_of_nonneg_left hhi (by norm_num)
      _ = 2*(∑ i ∈ Finset.range 24, (logZ t)^(2*i+1)/(2*i+1)) +
          2*(logZ t)^49/(49*(1-(logZ t)^2)) := by ring

theorem log_dyadic_24term_sharp_interval
    (t : ℝ) (k : ℕ)
    (ht1 : (2:ℝ)^k ≤ t)
    (ht2 : t ≤ 2*(2:ℝ)^k) :
    (k:ℝ)*logPoly24 (logZ 2) +
      logPoly24 (logZ (t/(2:ℝ)^k)) ≤ Real.log t ∧
    Real.log t ≤
      (k:ℝ)*(logPoly24 (logZ 2)+logError24Sharp 2) +
        logPoly24 (logZ (t/(2:ℝ)^k)) +
          logError24Sharp (t/(2:ℝ)^k) := by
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
  obtain ⟨hl2,hu2⟩ := log_24term_sharp_interval 2 (by norm_num) (le_rfl)
  obtain ⟨hlt,hut⟩ := log_24term_sharp_interval (t/d) hratLo hratHi
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have hL := add_le_add (mul_le_mul_of_nonneg_left hl2 hk) hlt
  have hU := add_le_add (mul_le_mul_of_nonneg_left hu2 hk) hut
  constructor
  · change (k:ℝ)*logPoly24 (logZ 2) +
        logPoly24 (logZ (t/d)) ≤ Real.log t
    rw [hLog]
    exact hL
  · change Real.log t ≤ (k:ℝ)*(logPoly24 (logZ 2) + logError24Sharp 2) +
        logPoly24 (logZ (t/d)) + logError24Sharp (t/d)
    rw [hLog]
    linarith

#print axioms log_24term_sharp_interval
#print axioms log_dyadic_24term_sharp_interval
end GPT6Strike
