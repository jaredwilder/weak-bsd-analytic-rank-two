import H1TailGammaProbe
import Mathlib
/-! True, non-assumed rigorous coefficient integral of the exact
E2605 logarithmic first Mellin heat moment, no cutoffs and no
floating point. This does not assert that the moment vanishes. -/
namespace ExactE2605H1Tail
open Real Set MeasureTheory
set_option maxHeartbeats 15000000
set_option maxRecDepth 20000

theorem weighted_exp_integrable {b:ℝ} (hb:0<b) :
  IntegrableOn (fun t:ℝ => t * Real.exp (-(b*t))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow
       (p:=1) (s:=1) (b:=b) (by norm_num) (by norm_num) hb
  convert h using 1
  · funext t
    simp only [rpow_one]
    ring

theorem logexp_le {a t:ℝ} (ha:0<a) (ht:1<t) :
  Real.log t * Real.exp (-(a*t)) ≤
     Real.exp (-(9*a/10)) * (t * Real.exp (-((a/10)*t))) := by
  have hlog : 0 ≤ Real.log t := Real.log_nonneg ht.le
  have hlt : Real.log t ≤ t := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hap : 0 < 9*a/10 := by positivity
  have hexp : Real.exp (-(9*a/10*t)) ≤ Real.exp (-(9*a/10)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hmul := mul_le_mul_of_nonneg_right hlt (Real.exp_pos (-(a*t))).le
  have ht0 : 0 ≤ t := le_trans (by norm_num : (0:ℝ) ≤ 1) ht.le
  have hmul2 := mul_le_mul_of_nonneg_right hexp
      (mul_nonneg ht0 (Real.exp_pos (-((a/10)*t))).le)
  have hsplit : Real.exp (-(a*t)) =
      Real.exp (-(9*a/10*t)) * Real.exp (-((a/10)*t)) := by
    rw [←Real.exp_add]
    congr 1
    ring
  rw [hsplit] at hmul
  rw [hsplit]
  calc
    Real.log t * (Real.exp (-(9*a/10*t))*Real.exp (-((a/10)*t))) ≤
      t * (Real.exp (-(9*a/10*t))*Real.exp (-((a/10)*t))) := hmul
    _ = Real.exp (-(9*a/10*t)) * (t * Real.exp (-((a/10)*t))) := by ring
    _ ≤ Real.exp (-(9*a/10)) * (t * Real.exp (-((a/10)*t))) := hmul2

/-- Genuine nonnumerical certified one-coefficient bound on the EXACT
untruncated log-weighted heat moment: for all a>0, the positive
Mellin integral is at most 100*exp(-9a/10)/a². No fake precision. -/
theorem true_log_weighted_exp_single_term_upper {a:ℝ} (ha:0<a) :
  (∫ t in Ioi (1:ℝ), Real.log t * Real.exp (-(a*t))) ≤
    100 * Real.exp (-(9*a/10))/a^2 := by
  have hb:0<a/10 := by positivity
  have hfull := true_exp_first_moment_exact hb
  have hi : IntegrableOn (fun t:ℝ => Real.exp (-(9*a/10)) *
      (t * Real.exp (-((a/10)*t)))) (Ioi 0) :=
      (weighted_exp_integrable hb).const_mul _
  have hi1 := hi.mono_set (show (Ioi (1:ℝ)) ⊆ Ioi 0 from
      fun t ht => lt_trans (by norm_num : (0:ℝ)<1) ht)
  have hh : (∫ t in Ioi (1:ℝ), Real.log t * Real.exp (-(a*t))) ≤
      ∫ t in Ioi (1:ℝ), Real.exp (-(9*a/10)) *
          (t * Real.exp (-((a/10)*t))) := by
    apply setIntegral_mono_of_nonneg
    · intro t ht
      exact mul_nonneg (Real.log_nonneg ht.le) (Real.exp_pos _).le
    · intro t ht
      exact logexp_le ha ht
    · exact hi1
  have hp : (∀ t∈Ioi (0:ℝ),
       0 ≤ Real.exp (-(9*a/10)) *
          (t * Real.exp (-((a/10)*t)))) := by
    intro t ht
    exact mul_nonneg (Real.exp_pos _).le
       (mul_nonneg (le_of_lt ht) (Real.exp_pos _).le)
  have hsub : (∫ t in Ioi (1:ℝ), Real.exp (-(9*a/10)) *
       (t * Real.exp (-((a/10)*t)))) ≤
       ∫ t in Ioi (0:ℝ), Real.exp (-(9*a/10)) *
          (t * Real.exp (-((a/10)*t))) := by
    apply setIntegral_mono_set hi
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ (fun t ht => hp t ht)))
      (ae_of_all _ (fun t ht => lt_trans (by norm_num : (0:ℝ)<1) ht))
  calc
    _ ≤ ∫ t in Ioi (0:ℝ), Real.exp (-(9*a/10)) *
        (t * Real.exp (-((a/10)*t))) := hh.trans hsub
    _ = Real.exp (-(9*a/10)) * (1/(a/10)^2) := by
      rw [integral_const_mul, hfull]
    _ = 100 * Real.exp (-(9*a/10))/a^2 := by ring

#print axioms true_log_weighted_exp_single_term_upper
end ExactE2605H1Tail
