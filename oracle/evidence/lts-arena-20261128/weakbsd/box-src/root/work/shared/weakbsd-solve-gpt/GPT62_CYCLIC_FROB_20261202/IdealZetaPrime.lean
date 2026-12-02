import IdealZetaIdentity
namespace GPT62Cyclic
open NumberField Ideal Filter Set IsDedekindDomain Asymptotics
open scoped Topology nonZeroDivisors
noncomputable section
set_option maxHeartbeats 600000
variable (K:Type*) [Field K] [NumberField K]
theorem prime_inj : Function.Injective (fun p:P K => (⟨p.asIdeal,p.ne_bot⟩:J K)) :=
  fun p q h => HeightOneSpectrum.ext (congrArg Subtype.val h)
theorem pw_summable {s:ℝ} (hs:1<s) : Summable (pw K s) := by
  change Summable (fun p:P K => iw K s (⟨p.asIdeal,p.ne_bot⟩:J K))
  exact (iw_summable K hs).comp_injective (prime_inj K)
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
#print axioms pw_summable
#print axioms iw_limit
end GPT62Cyclic
