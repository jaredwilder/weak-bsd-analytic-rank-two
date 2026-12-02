import IdealZetaSummability
namespace GPT62Cyclic
open NumberField Ideal Filter Set IsDedekindDomain Asymptotics
open scoped Topology nonZeroDivisors
noncomputable section
set_option maxHeartbeats 600000
variable (K:Type*) [Field K] [NumberField K]
theorem iz_eq_nw {s:ℝ} (hs:1<s) : iz K s=∑' n, nw K s n := by
  unfold iz
  have h := enn_total K s
  rw [←ENNReal.ofReal_tsum_of_nonneg (iw_nonneg K s) (iw_summable K hs),
    ←ENNReal.ofReal_tsum_of_nonneg (nw_nonneg K s) (nw_summable K hs)] at h
  simpa only [ENNReal.toReal_ofReal (tsum_nonneg (iw_nonneg K s)), ENNReal.toReal_ofReal (tsum_nonneg (nw_nonneg K s))] using congrArg ENNReal.toReal h

theorem zeta_eq_iz {s:ℝ} (hs:1<s) : dedekindZeta K s=(iz K s:ℂ) := by
  rw [iz_eq_nw K hs,Complex.ofReal_tsum,dedekindZeta,LSeries]
  apply tsum_congr
  intro n
  by_cases hn:n=0
  · simp [hn,LSeries.term_def,nw]
  · rw [LSeries.term_of_ne_zero hn,nw,if_neg hn,Complex.ofReal_mul,
      Real.rpow_neg (by positivity),Complex.ofReal_inv,Complex.ofReal_cpow (by positivity),div_eq_mul_inv]
    simp [coeff]
end
#print axioms zeta_eq_iz
end GPT62Cyclic
