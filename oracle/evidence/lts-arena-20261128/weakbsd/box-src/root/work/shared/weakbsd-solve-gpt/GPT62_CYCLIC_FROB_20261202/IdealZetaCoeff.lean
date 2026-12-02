import IdealZetaBase
namespace GPT62Cyclic
open NumberField Ideal Filter Set IsDedekindDomain Asymptotics
open scoped Topology nonZeroDivisors
noncomputable section
set_option maxHeartbeats 600000
variable (K:Type*) [Field K] [NumberField K]
theorem nw_summable {s:ℝ} (hs:1<s) : Summable (nw K s) := by
  have hO : (fun n:ℕ => ∑ k∈Finset.Icc 1 n, coeff K k) =O[atTop]
      (fun n => (n:ℝ)^ (1:ℝ)) := by
    simp only [Real.rpow_one]
    apply isBigO_of_div_tendsto_nhds (l:=atTop) _ (dedekindZeta_residue K)
    · exact coeff_sum_tendsto K
    · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      simp [hn.ne']
  have hh := LSeriesSummable_of_sum_norm_bigO_and_nonneg hO (coeff_nonneg K)
      (by norm_num : (0:ℝ)≤1) (show (1:ℝ)<(s:ℂ).re from hs)
  apply Complex.summable_ofReal.mp
  apply hh.congr
  intro n
  by_cases hn:n=0
  · simp [hn,LSeries.term_def,nw]
  · rw [LSeries.term_of_ne_zero hn,nw,if_neg hn,Complex.ofReal_mul,
      Real.rpow_neg (by positivity),Complex.ofReal_inv,Complex.ofReal_cpow (by positivity),div_eq_mul_inv]
    norm_cast
end
#print axioms nw_summable
end GPT62Cyclic
