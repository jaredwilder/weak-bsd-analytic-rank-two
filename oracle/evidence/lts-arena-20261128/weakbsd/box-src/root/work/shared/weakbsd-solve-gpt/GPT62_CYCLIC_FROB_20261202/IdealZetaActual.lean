import IdealZetaFiber
namespace GPT62Cyclic
open NumberField Ideal Filter Set IsDedekindDomain Asymptotics
open scoped Topology nonZeroDivisors
noncomputable section
set_option maxHeartbeats 600000
variable (K:Type*) [Field K] [NumberField K]
theorem iw_summable {s:ℝ} (hs:1<s) : Summable (iw K s) := by
  have hh : (∑' I:J K,ENNReal.ofReal (iw K s I))≠⊤ := by
    rw [enn_total,←ENNReal.ofReal_tsum_of_nonneg (nw_nonneg K s) (nw_summable K hs)]
    exact ENNReal.ofReal_ne_top
  exact (ENNReal.summable_toReal hh).congr (fun I => ENNReal.toReal_ofReal (iw_nonneg K s I))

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

theorem prime_inj : Function.Injective (fun p:P K => (⟨p.asIdeal,p.ne_bot⟩:J K)) :=
  fun p q h => HeightOneSpectrum.ext (congrArg Subtype.val h)
theorem pw_summable {s:ℝ} (hs:1<s) : Summable (pw K s) :=
  (iw_summable K hs).comp_injective (prime_inj K)
theorem prime_norm_ge_two (p:P K) : 2≤absNorm p.asIdeal := by
  have h0 : absNorm p.asIdeal≠0 := fun h => p.ne_bot (absNorm_eq_zero_iff.mp h)
  have h1 : absNorm p.asIdeal≠1 := fun h => p.isPrime.ne_top (absNorm_eq_one_iff.mp h)
  omega
theorem iw_limit :
    Tendsto (fun s:ℝ => (s-1)*iz K s) (𝓝[>]1) (𝓝 (dedekindZeta_residue K)) := by
  have hh := (Complex.continuous_re.tendsto _).comp (tendsto_sub_one_mul_dedekindZeta_nhdsGT K)
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : 1<s := hs
  simp [Function.comp_apply,zeta_eq_iz K hs',Complex.mul_re]
end
#print axioms iw_summable
#print axioms zeta_eq_iz
#print axioms pw_summable
#print axioms iw_limit
end GPT62Cyclic
