import Mathlib
/-!
Rigorously checked arctanh-series certificate for real logarithms.
For all real 1≤t≤2, a 24-term rational polynomial bounds log t
between two explicit finite expressions, with a nonnegative rational
geometric remainder. Exactly matches the sign-safe interval checker
used by the E2605 finite-grid witness. No external float.
-/
namespace GPT6Strike
open Real Finset
set_option maxHeartbeats 10000000

noncomputable def logZ (t : ℝ) : ℝ := (t-1)/(t+1)

noncomputable def logPoly24 (z : ℝ) : ℝ :=
  2 * ∑ i ∈ Finset.range 24, z^(2*i+1)/(2*i+1)

theorem logZ_bounds (t : ℝ) (ht1 : 1 ≤ t) (ht2 : t ≤ 2) :
  0 ≤ logZ t ∧ logZ t ≤ 1/3 ∧ logZ t < 1 := by
  have htpos : 0 < t+1 := by linarith
  have h0 : 0 ≤ (t-1)/(t+1) := div_nonneg (by linarith) htpos.le
  have hthird : (t-1)/(t+1) ≤ 1/3 := by
    apply (div_le_iff₀ htpos).mpr
    linarith
  change 0 ≤ (t-1)/(t+1) ∧ _
  exact ⟨h0,hthird,lt_of_le_of_lt hthird (by norm_num)⟩

private theorem logZ_reconstruct (t : ℝ) (ht1 : 1 ≤ t) :
  t = (1+logZ t)/(1-logZ t) := by
  have htpos : 0 < t+1 := by linarith
  have hden : 1-logZ t ≠ 0 := by
    unfold logZ
    apply sub_ne_zero.mpr
    intro h
    apply (show (2:ℝ) ≠ 0 by norm_num)
    have he : t-1 = t+1 := (div_eq_one_iff_eq htpos.ne').mp h.symm
    linarith
  unfold logZ at *
  field_simp
  ring

/-- A fully kernel-proved two-sided log enclosure that needs only the
24-term polynomial and a rational remainder at z=(t-1)/(t+1). -/
theorem log_24term_interval (t : ℝ) (ht1 : 1 ≤ t) (ht2 : t ≤ 2) :
  logPoly24 (logZ t) ≤ Real.log t ∧
  Real.log t ≤ logPoly24 (logZ t) +
    2 * (logZ t)^49/(1-(logZ t)^2) := by
  obtain ⟨hz0,hzThird,hzlt⟩ := logZ_bounds t ht1 ht2
  have heq : Real.log ((1+logZ t)/(1-logZ t))=Real.log t :=
    congrArg Real.log (logZ_reconstruct t ht1).symm
  have hlo := Real.sum_range_le_log_div hz0 hzlt 24
  have hhi := Real.log_div_le_sum_range_add hz0 hzlt 24
  change (∑ i ∈ range 24, (logZ t)^(2*i+1)/(2*i+1)) ≤
    1/2 * Real.log ((1+logZ t)/(1-logZ t)) at hlo
  change 1/2*Real.log ((1+logZ t)/(1-logZ t)) ≤
     (∑ i ∈ range 24, (logZ t)^(2*i+1)/(2*i+1)) +
        (logZ t)^49/(1-(logZ t)^2) at hhi
  unfold logPoly24
  constructor
  · rw [heq] at hlo
    calc
      2 * (∑ i ∈ range 24, (logZ t)^(2*i+1)/(2*i+1)) ≤
        2 * (1/2 * Real.log t) :=
        mul_le_mul_of_nonneg_left hlo (by norm_num)
      _ = Real.log t := by ring
  · rw [heq] at hhi
    calc
      Real.log t = 2 * (1/2 * Real.log t) := by ring
      _ ≤ 2 * ((∑ i ∈ range 24, (logZ t)^(2*i+1)/(2*i+1)) +
           (logZ t)^49/(1-(logZ t)^2)) :=
          mul_le_mul_of_nonneg_left hhi (by norm_num)
      _ = 2 * (∑ i ∈ range 24, (logZ t)^(2*i+1)/(2*i+1)) +
            2 * (logZ t)^49/(1-(logZ t)^2) := by ring

#print axioms logZ_bounds
#print axioms log_24term_interval
end GPT6Strike
